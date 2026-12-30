;;; macro-test.el --- tests for the reader and user macros -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; The reader is term-lisp's own: it accepts exactly the language's
;; grammar and refuses host-reader syntax.  The data it returns is also
;; the representation a macro consumes and produces, so the two are
;; tested together: a quotation is code, and expansion is ordinary
;; term-lisp code running over it.

;;; Code:

(require 'termlisp)
(require 'test-support)

;;; The reader

(ert-deftest tl-reader-reads-numbers ()
  "Integers, floats and exponent spellings are numbers, not symbols."
  (should (equal (termlisp-parse "0 42 -7") '(0 42 -7)))
  (should (equal (termlisp-parse "0.5 -1.5 .5 2.") '(0.5 -1.5 0.5 2.0)))
  (should (equal (termlisp-parse "1e2 -3.5E-2") '(100.0 -0.035))))

(ert-deftest tl-reader-leaves-plus-numbers-as-symbols ()
  "`+5' is a symbol: `+' names a function, so a sign is only `-'."
  (should (equal (termlisp-parse "+5 +") (list (intern "+5") '+)))
  ;; `?N' is a symbol too, not an Emacs character literal.
  (should (equal (termlisp-parse "?a ?N")
                 (list (intern "?a") (intern "?N")))))

(ert-deftest tl-reader-reads-strings-with-escapes ()
  "A string reads its escapes; an unknown escape is its character."
  (should (equal (termlisp-parse "\"a\\nb\\t\\\"c\\\\\"")
                 (list "a\nb\t\"c\\")))
  (should (equal (termlisp-parse "\"\\x41\"") (list "A")))
  (should (equal (termlisp-parse "\"a\\qb\"") (list "aqb"))))

(ert-deftest tl-reader-reads-quotation-forms ()
  "`'`, ` and `,@` read as the list heads the evaluator understands."
  (should (equal (termlisp-parse "'foo") '((quote foo))))
  (should (equal (termlisp-parse "`(a ,b ,@c)")
                 '((quasiquote (a (unquote b) (unquote-splicing c))))))
  (should (equal (termlisp-parse "`(a `(b ,,c))")
                 '((quasiquote (a (quasiquote (b (unquote (unquote c))))))))))

(ert-deftest tl-reader-skips-comments ()
  "A `;' comment runs to the end of the line and nothing more."
  (should (equal (termlisp-parse "1 ; two\n 3") '(1 3)))
  (should (equal (termlisp-parse ";; only a comment") nil)))

(ert-deftest tl-reader-refuses-host-syntax ()
  "Vectors, records, labels and characters are not term-lisp syntax."
  (dolist (src '("#(1 2)" "#s(hash-table)" "#:uninterned" "#1=(a b)"
                 "#. (1+ 2)" "[1 2]" "(a]"))
    (should-error (termlisp-parse src) :type 'termlisp-parse-error)))

(ert-deftest tl-reader-tuple-syntax ()
  "Braces read as an immutable tuple `(tuple ...)', empty braces give nil."
  (should (equal (termlisp-parse "{1 2 3}")
                 '((tuple 1 2 3))))
  (should (equal (termlisp-parse "{}")
                 '((tuple))))
  (should (equal (termlisp-parse "{x (+ 1 2) \"s\"}")
                 '((tuple x (+ 1 2) "s"))))
  (should-not (termlisp-read-complete-p "{1 2")))

(ert-deftest tl-reader-reports-position ()
  "A parse error names the line and column it happened at."
  (let ((err (should-error (termlisp-parse "(a\n  #(1))")
                           :type 'termlisp-parse-error)))
    (should (string-match-p "2:2" (error-message-string err)))))

(ert-deftest tl-reader-unclosed-input-is-a-parse-error ()
  "An input that runs out ends in a parse error naming the position."
  (dolist (src '("(a" "\"abc" "'"))
    (let ((err (should-error (termlisp-parse src)
                             :type 'termlisp-parse-error)))
      (should (string-match-p "unexpected end of input"
                              (error-message-string err))))))

;;; The reader is the code representation

(defun tl-macro-test--env ()
  "Return a fresh prelude environment checking and elaborating."
  (termlisp-load-prelude
   (termlisp-make-env '(:type-check t :elaborate t))))

(defun tl-macro-test--render (src &optional env)
  "Evaluate SRC in ENV (or a fresh checking prelude env) and render it.
Return \"ERR:<message>\" when evaluation signals."
  (condition-case e
      (termlisp-eval-submission src (or env (tl-macro-test--env)))
    (error (format "ERR:%s"
                   (if (stringp (cadr e)) (cadr e) (error-message-string e))))))

(ert-deftest tl-quote-returns-code-as-data ()
  "A quotation answers the very conses the reader returned."
  (should (equal (termlisp-eval "'(a 1 \"s\")" (tl-macro-test--env))
                 '(a 1 "s")))
  (should (eq (termlisp-eval "'foo" (tl-macro-test--env)) 'foo)))

(ert-deftest tl-quasiquote-unquotes-and-splices ()
  "`unquote` evaluates, `unquote-splicing` splices a proper list."
  (should (equal (termlisp-eval
                  "`(a ,(+ 1 2) ,@(code-list 'b 'c))"
                  (tl-macro-test--env))
                 '(a 3 b c))))

;;; Pattern macros

(ert-deftest tl-macro-expands-a-pattern ()
  "A macro is code from code: the pattern binds syntax and backquote builds."
  (should (equal (tl-macro-test--render
                  "(macro (twice x) `(Pair ,x ,x))\n(twice 3)")
                 "(Pair 3 3)"))
  ;; Expansion reaches inside a definition's body, not just the top level.
  (should (equal (tl-macro-test--render
                  (concat "(macro (twice x) `(Pair ,x ,x))\n"
                          "(define (double-pair y) (twice (+ y 1)))\n"
                          "(double-pair 4)"))
                 "(Pair 5 5)")))

(ert-deftest tl-macro-matches-a-constructor-head ()
  "A list parameter matches a form whose head is that symbol."
  (should (equal (tl-macro-test--render
                  (concat "(macro (swap (Pair a b)) `(Pair ,b ,a))\n"
                          "(swap (Pair 1 2))"))
                 "(Pair 2 1)")))

(ert-deftest tl-macro-literal-clauses-match-code ()
  "A quoted parameter matches that exact piece of code."
  (should (equal (tl-macro-test--render "(unless False 1)") "1"))
  (should (equal (tl-macro-test--render "(unless True 1)") "Unit"))
  (should (equal (tl-macro-test--render "(when True 1)") "1"))
  (should (equal (tl-macro-test--render "(when False 1)") "Unit"))
  ;; A test that is not a literal goes through the general clause, where
  ;; both arms must agree on a type -- `Unit' is the one that does.
  (should (equal (tl-macro-test--render
                  "(define (act b) (unless b Unit))\n(act False)")
                 "Unit")))

(ert-deftest tl-macro-rest-parameter-collects-the-tail ()
  "`(:list NAME)' binds the remaining argument forms as a list."
  (should (equal (tl-macro-test--render
                  (concat "(macro (call f (:list args)) `(,f ,@args))\n"
                          "(call + 1 2)"))
                 "3")))

(ert-deftest tl-macro-raw-function-gets-the-argument-forms ()
  "`(macro NAME EXPR)' installs the function EXPR evaluates to."
  (should (equal (tl-macro-test--render
                  (concat "(macro head-twice"
                          "  (lambda (args) `(Pair ,(code-head args) ,(code-head args))))\n"
                          "(head-twice 7)"))
                 "(Pair 7 7)")))

(ert-deftest tl-macro-splicing-expands-to-several-forms ()
  "`splice' lets one top-level call produce several forms."
  (should (equal (tl-macro-test--render
                  (concat "(macro (define-two)\n"
                          "  (splice (code-list 'define (code-list 'lib-one) 1)\n"
                          "          (code-list 'define (code-list 'lib-two) 2)))\n"
                          "(define-two)\n"
                          "(+ (lib-one) (lib-two))"))
                 "3")))

(ert-deftest tl-macro-gensym-builds-a-fresh-name ()
  "`gensym' yields a name no expansion can collide with."
  (should (equal (tl-macro-test--render
                  (concat "(macro (twice-value x)\n"
                          "  (let ((y (gensym \"y\")))\n"
                          "    `(let ((,y ,x)) (+ ,y ,y))))\n"
                          "(twice-value 5)"))
                 "10")))

(ert-deftest tl-macroexpand-exposes-the-expansion ()
  "`macroexpand-1' expands once and `macroexpand' expands to the head."
  (let ((env (tl-macro-test--env)))
    (termlisp-eval-submission "(macro (twice x) `(Pair ,x ,x))" env)
    (should (equal (termlisp-eval "(macroexpand-1 (twice 3))" env)
                   '(Pair 3 3)))
    (should (equal (termlisp-eval "(macroexpand (twice 3))" env)
                   '(Pair 3 3)))))

(ert-deftest tl-macro-must-be-defined-before-use ()
  "Expansion walks a submission in order, so a later macro is no help."
  (should (string-prefix-p
           "ERR:"
           (tl-macro-test--render "(twice 3)\n(macro (twice x) `(Pair ,x ,x))"))))

(ert-deftest tl-macro-expansion-is-bounded ()
  "A macro that expands to itself is refused, not looped on."
  (should (string-match-p
           "exceeded"
           (tl-macro-test--render "(macro (forever x) `(forever ,x))\n(forever 1)"))))

(ert-deftest tl-macro-refuses-a-mismatched-call ()
  "A call no clause matches names the macro."
  (should (string-match-p
           "No matching clause for only"
           (tl-macro-test--render "(macro (only 'Foo x) x)\n(only Bar baz)"))))

(ert-deftest tl-macro-cannot-mix-the-two-spellings ()
  "A name is either a pattern macro or a raw function macro, not both."
  (should (string-match-p
           "already defined as a pattern clause"
           (tl-macro-test--render
            (concat "(macro (mixed x) x)\n"
                    "(macro mixed (lambda (args) (code-head args)))")))))

;;; Macros and files

(ert-deftest tl-macro-defined-in-a-file-serves-the-same-file ()
  "A loaded file may define syntax and use it in later forms."
  (let* ((file (tl-test--tls-file
                (concat "(macro (twice x) `(Pair ,x ,x))\n"
                        "(define (lib-twice y) (twice y))\n"
                        "(provide \"macrolib\")")))
         (env (tl-macro-test--env)))
    (termlisp-load file env)
    (should (equal (termlisp-value->string (termlisp-eval "(lib-twice 3)" env))
                   "(Pair 3 3)"))))

(ert-deftest tl-macro-is-undone-by-remove ()
  "A load's macros are part of its snapshot, so `remove' takes them too."
  (let* ((file (tl-test--tls-file
                "(macro (lib-inc x) `(+ ,x 1))"))
         (env (tl-macro-test--env)))
    (termlisp-load file env)
    (should (equal (tl-macro-test--render "(lib-inc 1)" env) "2"))
    (termlisp-eval (format "(remove %S)" file) env)
    (should (string-prefix-p "ERR:" (tl-macro-test--render "(lib-inc 1)" env)))))

(ert-deftest tl-macro-clause-added-by-a-failed-load-rolls-back ()
  "A failed load restores the clauses of a macro it was extending.
The snapshot shares a macro's struct, so registering a clause has to
build a fresh one -- appending in place would survive the rollback."
  (let* ((env (tl-macro-test--env))
         (file (tl-test--tls-file
                (concat "(macro (mixed 'B) 2)\n"
                        "(this-name-is-not-defined)"))))
    (termlisp-eval-submission "(macro (mixed 'A) 1)" env)
    (should-error (termlisp-load file env))
    (should (equal (tl-macro-test--render "(mixed A)" env) "1"))
    (should (string-match-p
             "No matching clause for mixed"
             (tl-macro-test--render "(mixed B)" env)))))

(provide 'macro-test)
;;; macro-test.el ends here
