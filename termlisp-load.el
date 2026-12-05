;;; termlisp-load.el --- Load .tls files into an environment -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; The file entry points into a term-lisp environment.  They are thin:
;; a `.tls' file is read with `termlisp-parse-file', macro-expanded, and
;; evaluated form by form by the same evaluator a submission uses.  The
;; file is not an Emacs Lisp program, no host macros are defined for its
;; declarations, and nothing here binds `load-read-function' or asks the
;; Emacs reader to understand term-lisp syntax.
;;
;; The whole surface is therefore one sentence long: a `.tls' file is a
;; term-lisp source file.  Its top-level forms may be declarations,
;; expressions, or `macro' definitions; a file that defines a macro may
;; use it later in the same file, and a macro may expand to several
;; top-level forms.
;;
;; The old elisp-macro layer (`datatype', `define', `do', `class',
;; `instance', `:' and the monadic verbs as global elisp macros) is gone.
;; It existed only because `termlisp-load' handed the file to Emacs
;; `load'; the term-lisp reader has no such problem.  Two consequences
;; are worth stating because they used to be caveats:
;;
;;   - `termlisp-load' no longer pollutes the Emacs Lisp namespace.
;;   - A top-level `provide' or `require' is term-lisp's builtin, not
;;     elisp's, so a loaded library can name itself on either route.
;;
;; The `.tls' magic string remains as an editor hint.  It is a comment to
;; the term-lisp reader, and this file never writes it into a source
;; file: loading is a read-only operation on the program.

;;; Code:

(require 'termlisp-eval)

(defconst termlisp--magic-string
  ";;; -*- lexical-binding: t; mode: scheme; -*-"
  "First-line magic string marking a term-lisp (.tls) source file.
It names `scheme-mode' because that is the language the file is written
in.  The term-lisp reader treats the line as a comment; the string is an
editor hint, not syntax, and nothing inserts it into a file.")

(defconst termlisp--directory
  (file-name-directory (or load-file-name buffer-file-name))
  "Directory containing the termlisp sources.")

(defun termlisp-eval-file (file &optional env)
  "Evaluate the contents of FILE in ENV and return the last value.
The file is read and evaluated as one batch, exactly as `termlisp-eval'
evaluates a string.  Unlike `termlisp-load', this does not journal the
file for `remove'; it is the \"run this source\" entry point."
  (termlisp-eval (with-temp-buffer
                   (insert-file-contents file)
                   (buffer-string))
                 env))

(defun termlisp-load (file &optional env)
  "Load a `.tls' FILE into ENV (or a fresh env) and return ENV.
The file is parsed as term-lisp, expanded, and evaluated as one
transaction: success journals FILE so `remove' can undo it, and a
failure restores the environment and installs nothing.  Loading never
rewrites FILE."
  (let ((env (or env (termlisp-make-env))))
    (termlisp--load-file file env nil t)
    env))

(defun termlisp-load-prelude (&optional env)
  "Load the bundled prelude into ENV (or a fresh env) and return it.
The prelude is an ordinary `.tls' library on the same path as any other
file.  Its partial functions are deliberate -- `head' and `tail' match
only `Cons', and `if' is written clause by clause -- so its coverage
queue is not flushed: the load machinery drops it with the throwaway
queue `termlisp--load-invoke' binds.  The load is still a transaction,
so `remove' can undo the prelude like any other library."
  (let ((env (or env (termlisp-make-env)))
        (file (expand-file-name "termlisp-prelude.tls" termlisp--directory)))
    (termlisp--load-file file env nil nil)
    env))

(provide 'termlisp-load)
;;; termlisp-load.el ends here
