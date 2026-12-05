;;; termlisp-elaborate.el --- Dictionary-passing elaboration -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; Elaboration of class-method calls and dictionary passing.  After type
;; inference resolves a constraint to a concrete instance, each call
;; `(method arg...)' is rewritten to `(method DICT arg...)', where DICT is
;; the instance's runtime dictionary value (e.g. `FunctorMaybeDict').
;;
;; A *constrained* definition is additionally transformed into a
;; dictionary-passing one: its generalized class constraints become extra
;; dictionary parameters, and the method calls in its body that use those
;; constraints are rewritten to the corresponding parameter.  Calls to
;; such a function pass the dictionary resolved at the call site (a ground
;; instance) or the in-scope dictionary parameter (when the same
;; constraint is itself being passed through).
;;
;; The pass runs per top-level form:
;;   1. inference runs with `tl-elab-active' bound, recording method-call
;;      sites (`tl-elab-sites') and constrained-function call sites
;;      (`tl-elab-fn-sites');
;;   2. the final substitution (`tl-elab-bindings') zonks each constraint
;;      and either matches a given dictionary parameter or a ground
;;      instance (`tl-resolve-instance-dict', `tl-elab-given-dict');
;;   3. the form is rebuilt with the dictionaries inserted.

;;; Code:

(require 'cl-lib)
(require 'termlisp-base)
(require 'termlisp-types)

(declare-function tl-desugar-do "termlisp-eval" (form))
(declare-function tl-desugar-let "termlisp-eval" (form))
(declare-function tl-monad-let-p "termlisp-eval" (form))
(declare-function tl-desugar-monad-let "termlisp-eval" (form))
(declare-function tl-desugar-monad-deferred "termlisp-eval" (form))
(declare-function tl-desugar-monad-and "termlisp-eval" (form))
(declare-function tl-desugar-monad-when "termlisp-eval" (form))
(declare-function tl-rewrite-desugar "termlisp-eval" (env form))

(defun tl-instance-dict-term (env inst sub)
  "Return the dictionary term for INST given the matching substitution SUB.
An instance with a context is built by applying its dictionary constructor
to one recursively resolved sub-dictionary per context predicate."
  (if (tl-instance-context inst)
      (let ((subdicts
             (mapcar (lambda (c2)
                       (tl-resolve-instance-dict
                        env
                        (tl-constraint (tl-constraint-class c2)
                                       (tl-type-subst (tl-constraint-type c2) sub))
                        nil))
                     (tl-instance-context inst))))
        (and (cl-every #'identity subdicts)
             (cons (tl-instance-dict inst) subdicts)))
    (tl-instance-dict inst)))

(defun tl-resolve-instance-dict (env constraint bindings)
  "Return the dictionary for CONSTRAINT solved in ENV under BINDINGS.
Return nil when the constraint type is not ground or has no instance."
  (let ((ty (tl-apply-bindings (tl-constraint-type constraint) bindings)))
    (when (null (tl-free-tvars ty))
      (let ((insts (gethash (tl-constraint-class constraint)
                            (tl-env-instance-env env)))
            (found nil))
        (while (and insts (not found))
          (let ((m (tl-match-instance (tl-instance-head (car insts)) ty)))
            (when (car m)
              (setq found (tl-instance-dict-term env (car insts) (cdr m)))))
          (setq insts (cdr insts)))
        found))))

(defun tl-elab-given-dict (constraint given)
  "Return the dictionary parameter for CONSTRAINT in GIVEN, or nil.
GIVEN is an alist of constraint key -> dictionary parameter symbol."
  (cdr (assoc (tl-constraint-canonical-key constraint) given)))

(defun tl-elaborate-let (env bindings body given)
  "Elaborate a `Let' BODY, abstracting constrained bindings over dictionaries.
BINDINGS is the inference substitution; GIVEN maps in-scope constraints to
dictionary parameters."
  (let ((cur given) (nb nil))
    (dolist (b bindings)
      (let* ((info (assq b tl-elab-let-dicts))
             (cs (and info (cadr info)))
             (ds (and info (cddr info)))
             (expr (cadr b))
             (new-given cur))
        (when ds
          (cl-mapc (lambda (c d)
                     (push (cons (tl-constraint-canonical-key c) d) new-given))
                   cs ds))
        (let ((new-expr
               (if (and ds (consp expr) (eq (car expr) 'lambda))
                   (list 'lambda (append ds (cadr expr))
                         (tl-elaborate-tree env bindings (caddr expr) new-given))
                 (tl-elaborate-tree env bindings expr cur))))
          (push (list (car b) new-expr) nb)
          (setq cur new-given))))
    (list 'Let (nreverse nb)
          (mapcar (lambda (e) (tl-elaborate-tree env bindings e cur)) body))))

(defun tl-elaborate-tree (env bindings form given)
  "Rebuild FORM, inserting dictionaries at method and function call sites.
BINDINGS is the substitution from the inference pass; GIVEN maps the
enclosing define's constraints to their dictionary parameters."
  (cond
   ((atom form) form)
   ;; A case expression: the patterns are not expressions, so only the
   ;; scrutinee and the bodies are walked for dictionary insertion.
   ((and (consp form) (eq (car form) 'case))
    (let ((parsed (tl-case-clauses form)))
      (cons 'case
            (cons (tl-elaborate-tree env bindings (car parsed) given)
                  (mapcar (lambda (clause)
                            (list (car clause)
                                  (tl-elaborate-tree env bindings
                                                     (cadr clause) given)))
                          (cdr parsed))))))
   ;; A local binding form: abstract constrained bindings over dictionaries.
   ((and (consp form) (eq (car form) 'Let))
    (tl-elaborate-let env (nth 1 form) (cddr form) given))
   ;; A class-method call: a given dictionary or a resolved instance one.
   ((assq form tl-elab-sites)
    (let* ((c (cdr (assq form tl-elab-sites)))
           (dict (or (tl-elab-given-dict c given)
                     (tl-resolve-instance-dict env c bindings))))
      (if dict
          (cons (car form)
                (cons dict
                      (mapcar (lambda (a) (tl-elaborate-tree env bindings a given))
                              (cdr form))))
        (cons (car form)
              (mapcar (lambda (a) (tl-elaborate-tree env bindings a given))
                      (cdr form))))))
   ;; A call to a constrained function: pass each dictionary.
   ((assq form tl-elab-fn-sites)
    (let* ((cs (cdr (assq form tl-elab-fn-sites)))
           (dicts (mapcar (lambda (c)
                            (or (tl-elab-given-dict c given)
                                (tl-resolve-instance-dict env c bindings)))
                          cs)))
      (cons (car form)
            (append dicts
                    (mapcar (lambda (a) (tl-elaborate-tree env bindings a given))
                            (cdr form))))))
   (t (cons (tl-elaborate-tree env bindings (car form) given)
            (tl-elaborate-tree env bindings (cdr form) given)))))

(defun tl-elaborate-constrained-define (env form target cs)
  "Rewrite a constrained definition FORM with dictionary parameters.
TARGET is the define's `(NAME . PARAMS)'; CS are its generalized class
constraints.  Return the transformed define."
  (let ((given nil) (dicts nil) (i 0))
    (dolist (c cs)
      (let ((key (tl-constraint-canonical-key c)))
        (unless (assoc key given)
          (let ((dn (intern (format "$d%s%d" (tl-constraint-class c) i))))
            (setq i (1+ i))
            (push (cons key dn) given)
            (push dn dicts)))))
    (setq dicts (nreverse dicts))
    (cons 'define
          (cons (cons (car target) (append dicts (cdr target)))
                (list (tl-elaborate-tree env tl-elab-bindings
                                         (caddr form) given))))))

(declare-function tl-case-clauses "termlisp-eval" (form))

(defun tl-desugar-do-tree (form)
  "Return FORM with every `do' subterm replaced by its desugaring.
Rewritten before inference so that the elaborator walks the same shape
the type checker saw, and so that a recorded call site inside one lines
up with something the elaborator can find in the source.

`let' used to come this way for the same reason and no longer does.  A
`let' is now read as `tl-infer-ir-Let', which is where its bindings are
quantified; rewriting it into a lambda application here would hand the
elaborator a shape inference would never see again, and would make one
program polymorphic under `:type-check' and monomorphic under
`:elaborate' -- two answers, chosen by a flag that has nothing to do
with the program."
  (cond
   ((atom form) form)
   ((and (consp form) (eq (car form) 'case))
    ;; A pattern is not an expression: only the scrutinee and the clause
    ;; bodies get their `do's desugared.
    (let ((parsed (tl-case-clauses form)))
      (cons 'case
            (cons (tl-desugar-do-tree (car parsed))
                  (mapcar (lambda (clause)
                            (list (car clause)
                                  (tl-desugar-do-tree (cadr clause))))
                          (cdr parsed))))))
   ((and (consp form) (eq (car form) 'do))
    (tl-desugar-do-tree (tl-desugar-do form)))
   ((and (consp form) (eq (car form) 'monad-deferred))
    (tl-desugar-do-tree (tl-desugar-monad-deferred form)))
   ((and (consp form) (eq (car form) 'monad-and))
    (tl-desugar-do-tree (tl-desugar-monad-and form)))
   ((and (consp form) (eq (car form) 'monad-when))
    (tl-desugar-do-tree (tl-desugar-monad-when form)))
   ((tl-monad-let-p form)
    (tl-desugar-do-tree (tl-desugar-monad-let form)))
   (t (cons (tl-desugar-do-tree (car form))
            (tl-desugar-do-tree (cdr form))))))

(defun tl-elaborate-form (env form)
  "Infer top-level FORM in ENV, then apply dictionary-passing elaboration."
  (let ((form (tl-desugar-do-tree (tl-rewrite-desugar env form)))
        (tl-infer-constraints nil)
        (tl-occurrence-check (tl-env-option env :occurs-check))
        (tl-elab-active t)
        (tl-elab-sites nil)
        (tl-elab-fn-sites nil)
        (tl-elab-let-dicts nil)
        (tl-elab-bindings nil))
    (cond
     ((and (consp form) (memq (car form) '(datatype datatype-extension))) form)
     ((and (consp form) (eq (car form) ':)) (tl-register-signature env form) form)
     ((and (consp form) (eq (car form) 'class)) (tl-register-class env form) form)
     ((and (consp form) (eq (car form) 'instance)) (tl-register-instance env form) form)
     ((and (consp form) (eq (car form) 'macro)) form)
     ((and (consp form) (eq (car form) 'define))
      (let ((target (cadr form)))
        (if (and (consp target) (gethash (car target) (tl-env-method-env env)))
            form
          (tl-typecheck-define env form)
          (let* ((name (if (consp target) (car target) target))
                 (scheme (gethash name (tl-env-type-env env)))
                 (cs (and (tl-tscheme-p scheme) (tl-tscheme-constraints scheme))))
            (cond
             ((and cs (consp target))
              (tl-elaborate-constrained-define env form target cs))
             ((or tl-elab-sites tl-elab-fn-sites)
              (tl-elaborate-tree env tl-elab-bindings form nil))
             (t form))))))
     (t
      (let ((r (tl-infer (cons nil env) form)))
        (tl-close-constraints env nil tl-infer-constraints (cdr r) t)
        (if (or tl-elab-sites tl-elab-fn-sites)
            (tl-elaborate-tree env (cdr r) form nil)
          form))))))

(provide 'termlisp-elaborate)
;;; termlisp-elaborate.el ends here
