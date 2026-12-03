;;; termlisp-reader.el --- Read term-lisp source -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; A term-lisp reader written for term-lisp itself, not the Emacs Lisp
;; reader.  It knows exactly the grammar the language has:
;;
;;   form  := number | string | symbol | list
;;          | "'" form | "`" form | "," form | ",@" form
;;   list  := "(" form* ")"
;;
;; Everything else is a parse error.  In particular there are no vectors
;; or square brackets, records (`#s(...)'), character literals, uninterned
;; symbols (`#:foo'), `#' function quotes, or read-time evaluation
;; (`#.'): `#' is not a dispatch character at all, and a `[' is not
;; another spelling of a list.
;;
;; The reader produces ordinary Lisp data -- symbols, numbers, strings and
;; conses -- because that data is also the language's code representation.
;; A macro is therefore a term-lisp function from code to code, and the
;; quoted forms it consumes and produces are the very structures this
;; reader returns.
;;
;; Trust boundary: there is no read-time evaluation to disable, no
;; circular-structure syntax to bound, and no host reader extension that
;; can smuggle behaviour in.  Reading a string is therefore safe for
;; untrusted term-lisp source in the same sense that reading a fixed
;; grammar is: the grammar is the whole of what the reader does.
;;
;; A `.tls' file usually begins with the magic string
;; `termlisp--magic-string', which is a `;' comment to this reader.  The
;; magic string only tells an editor which mode to use; it is not part of
;; the language and nothing writes it.

;;; Code:

(require 'cl-lib)
(require 'termlisp-base)

(defconst termlisp--reader-whitespace
  (concat "\000-\040" (string #xa0))
  "Characters the reader skips as whitespace.
All C0 controls (0x00-0x20) and NBSP (0xA0) are trivia.  `skip-chars-forward'
reads the string as a character set, so the null-to-space range is one
range rather than a literal hyphen.")

(defconst termlisp--reader-token-stop
  (concat "^" termlisp--reader-whitespace "()[]{}'\";`,")
  "Characters that end a symbol or number token.
The leading `^' makes this the complement set for `skip-chars-forward':
everything except whitespace and the syntax characters is token material.")

(defconst termlisp--number-token-regexp
  (concat "\\`-?[0-9]+\\'"
          "\\|\\`-?\\([0-9]+\\.[0-9]*\\|[0-9]*\\.[0-9]+\\)\\([eE][-+]?[0-9]+\\)?\\'"
          "\\|\\`-?[0-9]+\\([eE][-+]?[0-9]+\\)\\'")
  "Tokens that are read as numbers rather than symbols.
Only a leading minus is a sign: `+5' is the symbol `+5', because `+'
names a function and a reader that read some `+N' as numbers would make
the two spellings of a sum disagree.")

(defun termlisp--reader-position ()
  "Return the reader's current `LINE:COLUMN'."
  (format "%d:%d" (line-number-at-pos) (current-column)))

(defun termlisp--reader-error (format-string &rest args)
  "Signal `termlisp-parse-error' at the current position.
FORMAT-STRING and ARGS are passed to `format'."
  (signal 'termlisp-parse-error
          (list (format "Parse error at %s: %s"
                        (termlisp--reader-position)
                        (apply #'format format-string args)))))

(defun termlisp--skip-trivia ()
  "Skip whitespace and `;' comments.
Return non-nil when a form follows."
  (skip-chars-forward termlisp--reader-whitespace)
  (let ((again t))
    (while (and again (not (eobp)))
      (setq again nil)
      (when (eq (char-after) ?\;)
        (end-of-line)
        (skip-chars-forward termlisp--reader-whitespace)
        (setq again t)))
    (not (eobp))))

(defun termlisp--read-required ()
  "Read one form, requiring that input remains.
An input that ends here is incomplete, not malformed, so this signals
`end-of-file' and the completeness question reports `wait'."
  (termlisp--skip-trivia)
  (when (eobp)
    (signal 'end-of-file nil))
  (termlisp--read-form))

(defun termlisp--read-list ()
  "Read a list.
Point is at the opening `('.  The empty list is nil, which is ordinary
Lisp data and the representation of an empty code list."
  (forward-char 1)
  (let ((forms nil))
    (while
        (progn
          (termlisp--skip-trivia)
          (cond
           ((eobp) (signal 'end-of-file nil))
           ((eq (char-after) ?\))
            (forward-char 1)
            nil)
           ((eq (char-after) ?\])
            (termlisp--reader-error
             "Unexpected `]' (term-lisp lists use parentheses)"))
           (t (push (termlisp--read-form) forms) t))))
    (nreverse forms)))

(defun termlisp--read-string ()
  "Read a double-quoted string.
Point is at the opening quote.  A string ending at end of input is
incomplete rather than malformed, so it too signals `end-of-file'."
  (forward-char 1)
  (let ((chars nil)
        (done nil))
    (while (not done)
      (cond
       ((eobp) (signal 'end-of-file nil))
       ((eq (char-after) ?\")
        (forward-char 1)
        (setq done t))
       ((eq (char-after) ?\\)
        (forward-char 1)
        (when (eobp)
          (signal 'end-of-file nil))
        (let ((esc (char-after)))
          (forward-char 1)
          (push (cond
                 ((eq esc ?n) ?\n)
                 ((eq esc ?t) ?\t)
                 ((eq esc ?r) ?\r)
                 ((eq esc ?f) ?\f)
                 ((eq esc ?v) ?\v)
                 ((eq esc ?a) ?\a)
                 ((eq esc ?b) ?\b)
                 ((eq esc ?e) ?\e)
                 ((eq esc ?0) ?\0)
                 ((eq esc ?\\) ?\\)
                 ((eq esc ?\") ?\")
                 ((eq esc ?x)
                  (let ((hex ""))
                    (while (and (not (eobp))
                                (looking-at-p "[0-9a-fA-F]"))
                      (setq hex (concat hex (char-to-string (char-after))))
                      (forward-char 1))
                    (if (= 0 (length hex))
                        ?x
                      (let ((n (string-to-number hex 16)))
                        (if (> n (max-char))
                            (termlisp--reader-error
                             "Character code out of range: \\x%s" hex)
                          n)))))
                 (t esc))
                chars)))
       (t
        (push (char-after) chars)
        (forward-char 1))))
    (apply #'string (nreverse chars))))

(defun termlisp--read-atom ()
  "Read a number or symbol token at point."
  (let ((start (point)))
    (skip-chars-forward termlisp--reader-token-stop)
    (if (= start (point))
        (termlisp--reader-error "Unexpected character `%c'" (char-after))
      (let ((token (buffer-substring-no-properties start (point))))
        (if (string-match-p termlisp--number-token-regexp token)
            ;; `string-to-number' answers an integer for `2.'; the dot
            ;; says the literal is a float, so say so here.
            (let ((n (string-to-number token)))
              (if (and (integerp n) (string-match-p "\\." token))
                  (float n)
                n))
          (intern token))))))

(defun termlisp--read-form ()
  "Read one form at point, advancing past it."
  (termlisp--skip-trivia)
  (when (eobp)
    (signal 'end-of-file nil))
  (let ((char (char-after)))
    (cond
     ((eq char ?\() (termlisp--read-list))
     ((eq char ?\)) (termlisp--reader-error "Unexpected `)'"))
     ((eq char ?\[)
      (termlisp--reader-error
       "Unsupported reader syntax `[' (term-lisp lists use parentheses)"))
     ((eq char ?\]) (termlisp--reader-error "Unexpected `]'"))
     ((eq char ?\')
      (forward-char 1)
      (list 'quote (termlisp--read-required)))
     ((eq char ?`)
      (forward-char 1)
      (list 'quasiquote (termlisp--read-required)))
     ((eq char ?,)
      (forward-char 1)
      (if (eq (char-after) ?@)
          (progn
            (forward-char 1)
            (list 'unquote-splicing (termlisp--read-required)))
        (list 'unquote (termlisp--read-required))))
     ((eq char ?\") (termlisp--read-string))
     ;; The reader has no `#' dispatch: these spellings belong to host
     ;; readers and are refused rather than quietly given a meaning.
     ((eq char ?#)
      (termlisp--reader-error
       "Unsupported reader syntax `#' (term-lisp has no vectors, records or character literals)"))
     ((memq char '(?{ ?}))
      (termlisp--reader-error "Unsupported reader syntax `%c'" char))
     (t (termlisp--read-atom)))))

(defun termlisp-parse (string)
  "Read all top-level forms from STRING and return them as a list."
  (with-temp-buffer
    (insert string)
    (goto-char (point-min))
    (let ((forms nil))
      (condition-case err
          (while (termlisp--skip-trivia)
            (push (termlisp--read-form) forms))
        (end-of-file
         (signal 'termlisp-parse-error
                 (list (format "Parse error at %s: unexpected end of input"
                               (termlisp--reader-position)))))
        (termlisp-parse-error
         (signal 'termlisp-parse-error (cdr err)))
        (error
         (signal 'termlisp-parse-error
                 (list (format "Parse error at %s: %s"
                               (termlisp--reader-position)
                               (error-message-string err))))))
      (nreverse forms))))

(defun termlisp-parse-file (file)
  "Read all top-level forms from FILE."
  (with-temp-buffer
    (insert-file-contents file)
    (termlisp-parse (buffer-string))))

(defun termlisp-read-complete-p (string)
  "Return non-nil when STRING reads to its end as top-level forms.
Whitespace and comments are skipped, with the same reader as
`termlisp-parse'.  Hitting the end of file while reading a form means
more input is needed, so the answer is nil; any other read error does not
mean more input, and is reported when the input is evaluated."
  (with-temp-buffer
    (insert string)
    (goto-char (point-min))
    (condition-case nil
        (progn
          (while (termlisp--skip-trivia)
            (termlisp--read-form))
          t)
      (end-of-file nil)
      (error t))))

(provide 'termlisp-reader)
;;; termlisp-reader.el ends here
