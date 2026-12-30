;;; termlisp-pattern.el --- Pattern parsing and matching -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; A compiled pattern is a list whose car is a tag:
;;   (wild)            match anything, bind nothing
;;   (var . NAME)      bind NAME
;;   (lit EXPR)        compare with value of EXPR
;;   (dot EXPR)        compare with value of EXPR, and say what it means
;;   (con . (NAME . SUBPATTERNS))
;;   (rest . NAME)     bind remaining sequence elements as they stand
;;   (list-rest . NAME) bind remaining values as a termlisp List
;;   (lam . NAME)      bind a function value
;;   (guard SUBPAT EXPR)
;;   (or PAT...)
;;   (and PAT...)
;; `tl-match' returns a cons `(ok . bindings)' or nil.
;;
;; `lit' and `dot' run the same check -- evaluate the expression in the
;; definition's scope and compare it with the value on offer -- and are
;; still different patterns, because the checker reads them differently
;; and only one of them says what the value *is*.
;;
;; A literal is a constant the checker cannot enumerate: `(:literal 1)'
;; matches one value out of a type whose values it has no way to list,
;; so a column of literals can never be shown complete.  A dot is a
;; computed term, and the reason it exists is the opposite one.  It is
;; the programmer telling the checker what stands at a position that a
;; constructor pattern could not name -- a variable that must already be
;; *that* value, or an expression that has been reduced to one:
;;
;;   (define (f (:dot (plus n m))) ...)   ; only when the argument is
;;                                        ; already `plus n m' reduced
;;   (define (g (:dot k)) ...)           ; only when the argument is
;;                                        ; the value of `k', which is
;;                                        ; not a pattern otherwise --
;;                                        ; a bare `k' would bind it
;;
;; At the value level it constrains nothing that a literal would not.
;; What it buys is at the type level: `tl-clause--pattern-term' hands
;; the checker the term itself, so the codomain can reduce under it the
;; way it reduces under a constructor.  Without the dot there is no way
;; to say "assume this position is that term" -- the alternative is to
;; bind it and hope, which constrains nothing.

;;; Code:

(require 'cl-lib)
(require 'termlisp-base)
(require 'termlisp-machine)

(cl-defstruct (tl-match-ctx (:constructor tl-make-match-ctx))
  force lit-eval guard-eval lambda-value)

(defun tl-params-normalize (params)
  "Return PARAMS with a rest parameter written in one canonical way.
A lambda or `define' parameter list may end in a dotted tail,
`(a b . rest)', or in the explicit `(a b (:rest rest))'.  Both mean the
same thing and both become `(a b (:rest rest))'.  A bare symbol, as in
`(lambda args ...)', is the extreme case of the dotted form: it collects
every argument.  A list with no rest marker is returned unchanged, so
this is idempotent."
  (cond
   ((and (symbolp params) params)
    ;; A bare symbol parameter list, `(lambda args ...)', collects every
    ;; argument.  `_' is the same shape and simply ignores them.  The
    ;; empty list is the ordinary nullary parameter list, so it must not
    ;; take this branch even though nil is a symbol.
    (list (list :rest params)))
   ((not (listp params))
    (signal 'termlisp-error
            (list (format "Malformed parameter list: %S" params))))
   (t
    (let ((fixed nil) (rest nil) (ps params) (done nil))
      (while (and (consp ps) (not done))
        (let* ((p (car ps))
               (tail (cdr ps)))
          (cond
           ((eq p '.)
            ;; The source reader keeps `.` as an ordinary symbol in a
            ;; proper list, so the dotted tail arrives as `(. NAME)'.
            (unless (and (consp tail) (null (cdr tail))
                         (symbolp (car tail)))
              (signal 'termlisp-error
                      (list (format "Malformed dotted parameter list: %S"
                                    params))))
            (setq rest (car tail)
                  done t))
           ((and (consp p) (eq (car p) :rest))
            (unless (and (= (length p) 2) (symbolp (cadr p)))
              (signal 'termlisp-error
                      (list (format "Malformed rest parameter: %S" p))))
            (when (consp tail)
              (signal 'termlisp-error
                      (list "A rest parameter must be last")))
            (setq rest (cadr p)
                  done t))
           (t
            (push p fixed)
            (cond
             ((null tail) (setq done t))
             ((consp tail) (setq ps tail))
             ;; Generated code may hand over a real dotted pair rather
             ;; than the reader's flattened spelling.
             ((symbolp tail)
              (setq rest tail
                    done t))
             (t
              (signal 'termlisp-error
                      (list (format "Malformed parameter list: %S"
                                    params)))))))))
      (append (nreverse fixed)
              (and rest (list (list :rest rest))))))))

(defun tl-params-split (params)
  "Return `(FIXED . REST)' for PARAMS.
FIXED is the list of ordinary parameters and REST the name collected
from a canonical `(:rest NAME)', or nil.  PARAMS is normalised first,
so a dotted tail and the explicit marker are the same thing here."
  (let* ((params (tl-params-normalize params))
         (last-param (car (last params))))
    (if (and (consp last-param) (eq (car last-param) :rest))
        (cons (butlast params) (cadr last-param))
      (cons params nil))))

(defun tl-pattern-parse (pat &optional constructor-p)
  "Parse surface pattern PAT into a compiled pattern.
When CONSTRUCTOR-P is non-nil, a bare symbol satisfying it is parsed as a
nullary constructor pattern instead of a variable."
  (cond
   ((eq pat '_) '(wild))
   ((symbolp pat)
    (if (and constructor-p (funcall constructor-p pat))
        (list 'con pat)
      (cons 'var pat)))
   ((and (consp pat) (eq (car pat) :literal)) (list 'lit (cadr pat)))
   ((and (consp pat) (eq (car pat) :code)) (list 'code (cadr pat)))
   ;; Before the generic cons branch below, which would take `:dot' for a
   ;; constructor called `:dot' and parse its argument as a subpattern.
   ((and (consp pat) (eq (car pat) :dot)) (list 'dot (cadr pat)))
   ((and (consp pat) (eq (car pat) :list)) (cons 'rest (cadr pat)))
   ;; `:rest' is the runtime spelling: the remaining arguments are a
   ;; termlisp `List', not the list of syntax `:list' collects for a
   ;; macro.  Keeping the tags apart is what lets both live in one
   ;; matcher.
   ((and (consp pat) (eq (car pat) :rest)) (cons 'list-rest (cadr pat)))
   ((and (consp pat) (eq (car pat) :lambda)) (cons 'lam (cadr pat)))
   ((and (consp pat) (eq (car pat) 'guard))
    (list 'guard (tl-pattern-parse (nth 1 pat) constructor-p) (nth 2 pat)))
   ((and (consp pat) (eq (car pat) 'or))
    (cons 'or (mapcar (lambda (p) (tl-pattern-parse p constructor-p)) (cdr pat))))
   ((and (consp pat) (eq (car pat) 'and))
    (cons 'and (mapcar (lambda (p) (tl-pattern-parse p constructor-p)) (cdr pat))))
   ;; LFE-style tuple pattern: `(tuple PAT...)` matches a vector of equal
   ;; arity, binding each position by its subpattern.
   ((and (consp pat) (eq (car pat) 'tuple))
    (cons 'tuple (mapcar (lambda (p) (tl-pattern-parse p constructor-p)) (cdr pat))))
   ((consp pat)
    (cons 'con (cons (car pat)
                     (mapcar (lambda (p) (tl-pattern-parse p constructor-p)) (cdr pat)))))
   (t (signal 'termlisp-error (list (format "Bad pattern: %S" pat))))))

(defun tl-match (pat value bindings ctx)
  "Match compiled pattern PAT against VALUE, extending BINDINGS.
Return `(ok . bindings)'.  CTX provides force/lit-eval/guard-eval/lambda-value."
  (pcase (car pat)
    ('wild (cons t bindings))
    ('var
     (let* ((name (cdr pat))
            (cell (assq name bindings)))
       (if cell
           (if (tl-value-equal (cdr cell) value (tl-match-ctx-force ctx))
               (cons t bindings)
             nil)
         (cons t (cons (cons name value) bindings)))))
    ('lit
     (let ((expected (funcall (tl-match-ctx-lit-eval ctx) (cadr pat))))
       (if (tl-value-equal expected value (tl-match-ctx-force ctx))
           (cons t bindings)
         nil)))
    ;; A piece of syntax, compared as data.  Macro parameters use this
    ;; for a quoted literal such as `'True': the pattern names the datum
    ;; the caller must have written, not an expression to evaluate.
    ('code
     (if (equal (funcall (tl-match-ctx-force ctx) value) (cadr pat))
         (cons t bindings)
       nil))
    ;; The same check as a literal, reached by a different road and
    ;; meaning a different thing.  The expression is evaluated in the
    ;; definition's scope, with no clause bindings in force -- a dot
    ;; cannot refer to a name this very pattern would bind, because
    ;; nothing it says is available until after it has been decided.
    ;; It binds nothing either: what it constrains is the value on
    ;; offer, not a name for it.  Running it through `lit-eval' rather
    ;; than a dot-specific hook is deliberate -- there is only one
    ;; expression to evaluate and one value to compare, and a second
    ;; hook would be a place for the two to drift apart.
    ('dot
     (let ((expected (funcall (tl-match-ctx-lit-eval ctx) (cadr pat))))
       (if (tl-value-equal expected value (tl-match-ctx-force ctx))
           (cons t bindings)
         nil)))
    ('con
     (let* ((name (cadr pat))
            (subpats (cddr pat))
            (v (funcall (tl-match-ctx-force ctx) value)))
       (cond
        ((null subpats)
         (when (eq v name) (cons t bindings)))
       ((and (consp v) (eq (car v) name))
        (tl-match-seq subpats (cdr v) bindings ctx))
       (t nil))))
     ('tuple
      ;; LFE-style tuple pattern: match a vector of equal arity, position
      ;; by position.  The value is already forced to WHNF by the driver.
      (let* ((subpats (cdr pat))
             (v (funcall (tl-match-ctx-force ctx) value)))
        (cond
         ((and (vectorp v) (= (length v) (length subpats)))
          (tl-match-seq subpats v bindings ctx))
         (t nil))))
    ('lam
     (cons t (cons (cons (cdr pat)
                         (funcall (tl-match-ctx-lambda-value ctx) value))
                   bindings)))
    ('guard
     (let ((r (tl-match (nth 1 pat) value bindings ctx)))
       (when r
         (let ((g (funcall (tl-match-ctx-guard-eval ctx) (nth 2 pat) (cdr r))))
           (when (tl-true-value-p g) r)))))
    ('or
     (let ((pats (cdr pat)) (result nil))
       (while (and pats (not result))
         (setq result (tl-match (car pats) value bindings ctx))
         (setq pats (cdr pats)))
       result))
    ('and
     (let ((pats (cdr pat)) (r (cons t bindings)) (ok t))
       (while (and pats ok)
         (setq r (tl-match (car pats) value (cdr r) ctx))
         (unless r (setq ok nil))
         (setq pats (cdr pats)))
       (when ok r)))
    (_ (signal 'termlisp-error (list (format "Bad compiled pattern: %S" pat))))))

(defun tl-match-seq (pats values bindings ctx)
  "Match PATS against VALUES; exact arity unless a `rest' pattern is present."
  (let ((ok t) (pats pats) (values values) (bindings bindings))
    (while (and pats ok)
      (let ((pat (car pats)))
        (if (memq (car pat) '(rest list-rest))
            (if (cdr pats)
                (signal 'termlisp-error
                        (list (format "A rest pattern must be last: %S" pats)))
              (progn
                (setq bindings
                      (cons (cons (cdr pat)
                                  (if (eq (car pat) 'list-rest)
                                      ;; The runtime rest parameter is an
                                      ;; ordinary termlisp list value.
                                      (let ((r 'Nil))
                                        (dolist (v (reverse values) r)
                                          (setq r (list 'Cons v r)))
                                        r)
                                    values))
                            bindings))
                (setq pats nil values nil)))
          (if (null values)
              (setq ok nil)
            (let ((r (tl-match pat (car values) bindings ctx)))
              (if r
                  (progn (setq bindings (cdr r))
                         (setq values (cdr values))
                         (setq pats (cdr pats)))
                (setq ok nil)))))))
    (when (and ok (null pats) (null values))
      (cons t bindings))))

(provide 'termlisp-pattern)
;;; termlisp-pattern.el ends here
