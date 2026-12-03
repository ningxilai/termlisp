;;; test-support.el --- shared assertions for the termlisp suites -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; Three macros build the data-driven suites in `prelude-test' and
;; `curry-howard-test': `tl-test-eval' asserts that a form renders as a
;; value, `tl-test-reject' that it fails with a message containing a
;; given fragment, and `tl-test-sub' that a call renders as a value
;; after a submission loaded.  All three evaluate in a *fresh* prelude
;; environment, so no test can leak definitions or type bindings into
;; the next one -- several cases deliberately define functions with the
;; same name.

;;; Code:

(require 'cl-lib)
(require 'ert)
(require 'termlisp)
(require 'termlisp-io)

(defun tl-test--render (form opts)
  "Evaluate FORM in a fresh prelude environment built from OPTS.
Return the rendered value, or \"ERR:...\" when FORM signals.  Termlisp's
own errors carry their message as the sole string element; anything else
falls back to `error-message-string' rather than printing the offending
argument, which is what a bare `(cadr err)' would do for a
`wrong-type-argument'."
  (let ((env (termlisp-load-prelude (termlisp-make-env opts))))
    (condition-case e
        (termlisp-value->string (termlisp-eval form env))
      (error (format "ERR:%s"
                     (if (stringp (cadr e)) (cadr e) (error-message-string e)))))))

(defmacro tl-test-eval (name form want &optional opts)
  "Define ERT test NAME asserting that FORM renders as WANT.
FORM is evaluated in a fresh prelude environment built from OPTS, which
may be nil to accept the defaults."
  `(ert-deftest ,name ()
     ,(format "Assert %S renders as %S." form want)
     (should (equal (tl-test--render ,form ,opts) ,want))))

(defmacro tl-test-reject (name form needle &optional opts)
  "Define ERT test NAME asserting that FORM is rejected mentioning NEEDLE.
FORM is evaluated in a fresh prelude environment built from OPTS, which
may be nil to accept the defaults.  The failure must carry the
`ERR:' marker as well, so an unexpected success is caught too."
  `(ert-deftest ,name ()
     ,(format "Assert %S is rejected mentioning %S." form needle)
     (let ((got (tl-test--render ,form ,opts)))
       (should (string-prefix-p "ERR:" got))
       (should (string-match-p (regexp-quote ,needle) got)))))

(defmacro tl-test-sub (name src call want &optional opts)
  "Define ERT test NAME asserting that CALL renders as WANT after SRC.
SRC is loaded into a fresh prelude environment built from OPTS
through `termlisp-eval-submission', the way a REPL submission
loads, and CALL is then evaluated in that environment.  WANT is
compared against the rendering, `ERR:...' included when CALL
signals."
  `(ert-deftest ,name ()
     ,(format "Assert %S renders as %S after %S." call want src)
     (let ((env (termlisp-load-prelude (termlisp-make-env ,opts))))
       (termlisp-eval-submission ,src env)
       (should (equal (condition-case e
                          (termlisp-value->string (termlisp-eval ,call env))
                        (error (format "ERR:%s"
                                       (if (stringp (cadr e)) (cadr e)
                                         (error-message-string e)))))
                      ,want)))))

(defun tl-test--coverage (src opts)
  "Evaluate SRC in a fresh prelude environment built from OPTS, then check coverage.
Return \"ok\" when neither evaluation nor the coverage check reports
anything, or \"ERR:<message>\" when either does.  Coverage is checked
after the whole submission, which is how the REPL and the file loader
behave, so this drives `termlisp-eval-submission': the driver runs the
check itself and drops the queue a submission that failed partway left
behind."
  (let ((env (termlisp-load-prelude (termlisp-make-env opts))))
    (condition-case e
        (progn (termlisp-eval-submission src env)
               "ok")
      (error (format "ERR:%s"
                     (if (stringp (cadr e)) (cadr e)
                       (error-message-string e)))))))

(defmacro tl-test-covers (name src opts)
  "Define ERT test NAME asserting SRC is accepted under coverage checking.
SRC is evaluated in a fresh prelude environment built from OPTS, which
must switch `:coverage' on."
  `(ert-deftest ,name ()
     ,(format "Assert %S is accepted under coverage checking." src)
     (should (equal (tl-test--coverage ,src ,opts) "ok"))))

(defmacro tl-test-coverage-reject (name src needle opts)
  "Define ERT test NAME asserting SRC's coverage check mentions NEEDLE.
SRC is evaluated in a fresh prelude environment built from OPTS, which
must switch `:coverage' on."
  `(ert-deftest ,name ()
     ,(format "Assert %S's coverage check mentions %S." src needle)
     (let ((got (tl-test--coverage ,src ,opts)))
       (should (string-prefix-p "ERR:" got))
       (should (string-match-p (regexp-quote ,needle) got)))))

(defun tl-test--alpha (datum)
  "Rename the ?N variables of DATUM to %1 %2 ... in first-appearance order.
The numbering `tl-type-to-datum' assigns follows traversal order, which
is an implementation detail; assertions are written against the stable
spelling instead.  A `?N' symbol is ordinary term-lisp syntax now, but
it is still not spelled in an assertion, because the reader hands it
back verbatim and the numbering is what is being abstracted."
  (let ((tbl (make-hash-table :test #'equal))
        (n 0))
    (cl-labels ((go (x)
                  (cond
                   ((and (symbolp x) (string-match-p "\\?[0-9]+" (symbol-name x)))
                    (or (gethash x tbl)
                        (puthash x (intern (format "%%%d" (cl-incf n))) tbl)))
                   ((consp x) (cons (go (car x)) (go (cdr x))))
                   (t x))))
      (go datum))))

(defun tl-test--type-datum (sexp)
  "Parse type SEXP and render it back as a datum with renamed variables."
  (tl-test--alpha (tl-type-to-datum (tl-type-parse sexp))))

(defmacro tl-test-type (name sexp want)
  "Define ERT test NAME asserting that type SEXP renders as WANT.
Parsing needs no environment, so this exercises the reader and the
renderer directly rather than going through `termlisp-eval'."
  `(ert-deftest ,name ()
     ,(format "Assert type %S renders as %S." sexp want)
     (should (equal (tl-test--type-datum ,sexp) ,want))))

(provide 'test-support)
;;; test-support.el ends here
