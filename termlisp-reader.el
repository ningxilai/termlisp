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

(defconst termlisp--number-digits "0123456789abcdefghijklmnopqrstuvwxyz"
  "Digits of the number syntax, least significant first value to last.")

(defconst termlisp--not-a-number 'termlisp--not-a-number
  "Sentinel returned by the number parser for a symbol token.")

(defun termlisp--normalize-fraction (n d)
  "Return the exact rational N/D, normalised, as a tower value."
  (when (zerop d)
    (termlisp--reader-error "Zero denominator in rational literal"))
  (when (< d 0)
    (setq n (- n) d (- d)))
  (let ((g (cl-gcd n d)))
    (setq n (/ n g) d (/ d g)))
  (if (= d 1) n (list 'frac n d)))

(defun termlisp--digit-value (ch)
  "Return the value of digit CH, or nil when CH is not a digit."
  (let ((pos (cl-position (downcase ch) termlisp--number-digits)))
    (and pos (< pos 36) pos)))

(defun termlisp--parse-integer (s radix)
  "Return the exact integer S denotes in RADIX, or nil.
An optional leading sign is accepted; every other character must be a
digit of RADIX."
  (let ((i 0) (n (length s)) (neg nil) (value 0) (ok (> (length s) 0)))
    (when (and ok (memq (aref s 0) '(?+ ?-)))
      (setq neg (eq (aref s 0) ?-)
            i 1)
      (when (= i n) (setq ok nil)))
    (while (and ok (< i n))
      (let ((d (termlisp--digit-value (aref s i))))
        (if (and d (< d radix))
            (setq value (+ (* value radix) d))
          (setq ok nil)))
      (setq i (1+ i)))
    (when ok (if neg (- value) value))))

(defun termlisp--special-real-p (x)
  "Return non-nil when X is an infinity or a NaN."
  (and (floatp x) (or (isnan x) (= (abs x) 1.0e+INF))))

(defun termlisp--signed-special-p (s)
  "Return non-nil when S spells `+inf.0', `-inf.0', `+nan.0' or `-nan.0'."
  (string-match-p "\\`[+-]\\(?:inf\\.0\\|nan\\.0\\)\\'" (downcase s)))

(defun termlisp--power-of-two-exponent (n)
  "Return K when the positive integer N is 2^K, or nil."
  (when (and (> n 0) (zerop (logand n (1- n))))
    (let ((k 0) (r n))
      (while (> r 1)
        (setq r (ash r -1) k (1+ k)))
      k)))

(defun termlisp--fraction->double (n d)
  "Round the exact fraction N/D to the nearest double.
The quotient of two double-rounded operands can be one unit in the last
place off, so the fraction becomes a long decimal first and the host
reader rounds it once, exactly as `string->number' must."
  (let* ((neg (< n 0))
         (n (abs n))
         (digits 800)
         (scale (expt 10 digits))
         (q (/ (* n scale) d))
         (qs (number-to-string q))
         (len (length qs))
         (s (if (> len digits)
                (concat (substring qs 0 (- len digits)) "."
                        (substring qs (- len digits)))
              (concat "0." (make-string (- digits len) ?0) qs))))
    (* (string-to-number s) (if neg -1 1))))

(defun termlisp--to-inexact-value (x)
  "Return X as a native double where X is an exact real."
  (cond ((floatp x) x)
        ((integerp x) (float x))
        ((and (consp x) (eq (car x) 'frac))
         (let* ((n (nth 1 x))
                (d (nth 2 x))
                (k (termlisp--power-of-two-exponent d)))
           (if k
               ;; A dyadic denominator scales by a power of two, so a
               ;; subnormal such as 1/2^1074 does not divide by an
               ;; infinite float; the scaling itself is exact.
               (* (float n) (expt 2.0 (- k)))
             (termlisp--fraction->double n d))))
        (t x)))

(defun termlisp--exact-zero-value-p (x)
  "Return non-nil when X is exactly zero."
  (cond ((integerp x) (zerop x))
        ((and (consp x) (eq (car x) 'frac)) (zerop (nth 1 x)))
        (t nil)))

(defun termlisp--exact-value-p (x)
  "Return non-nil when X is an exact real."
  (or (integerp x)
      (and (consp x) (eq (car x) 'frac))))

(defun termlisp--make-complex (re im)
  "Combine RE and IM into a complex number the way R6RS requires.
An exact-zero imaginary part collapses to RE; when either part is
inexact both become inexact."
  (cond
   ((termlisp--exact-zero-value-p im) re)
   ((or (not (termlisp--exact-value-p re))
        (not (termlisp--exact-value-p im)))
    (list 'cplx (termlisp--to-inexact-value re)
          (termlisp--to-inexact-value im)))
   (t (list 'cplx re im))))

(defun termlisp--apply-exactness (value decimalp exactness)
  "Apply EXACTNESS to parsed VALUE, or return nil when impossible.
DECIMALP says the syntax was a decimal or exponent form, which is
inexact by default.  `#e' cannot make an infinity or NaN exact."
  (cond
   ((eq exactness 'exact)
    (and (not (termlisp--special-real-p value)) value))
   ((eq exactness 'inexact)
    (termlisp--to-inexact-value value))
   (decimalp (termlisp--to-inexact-value value))
   (t value)))

(defun termlisp--parse-ureal-exact (s radix)
  "Parse unsigned real S in RADIX as an exact rational.
Return `(VALUE . DECIMALP)', where DECIMALP says a decimal point or an
exponent made the syntax inexact by default, or nil when S is not a
real."
  (let* ((marker (and (<= radix 14) (string-match "[eE]" s)))
         (mant (if marker (substring s 0 marker) s))
         (expstr (and marker (substring s (1+ marker))))
         (exp (cond ((null expstr) 0)
                    (t (termlisp--parse-integer expstr radix))))
         (dot (cl-position ?. mant)))
    (when exp
      (let* ((intpart (if dot (substring mant 0 dot) mant))
             (fracpart (if dot (substring mant (1+ dot)) ""))
             (flen (length fracpart))
             (intval (if (equal intpart "")
                         0
                       (termlisp--parse-integer intpart radix)))
             (fracval (if (equal fracpart "")
                          0
                        (termlisp--parse-integer fracpart radix))))
        (when (and intval fracval
                   (or (not (equal intpart ""))
                       (not (equal fracpart ""))))
          (let ((num (+ (* intval (expt radix flen)) fracval))
                (den (expt radix flen)))
            (when (>= exp 0)
              (setq num (* num (expt radix exp))))
            (when (< exp 0)
              (setq den (* den (expt radix (- exp)))))
            (cons (termlisp--normalize-fraction num den)
                  (or dot (not (null marker))))))))))

(defun termlisp--parse-real-value (s radix)
  "Return `(VALUE . DECIMALP)' for the real S in RADIX, or nil."
  (let* ((low (downcase s))
         (neg (string-prefix-p "-" low))
         (signed (or neg (string-prefix-p "+" low)))
         (unsigned (if (or (string-prefix-p "+" low)
                           (string-prefix-p "-" low))
                       (substring low 1)
                     low)))
    (cond
     ;; A bare sign is the symbol `+' or `-', not a number.
     ((equal unsigned "") nil)
     ;; The special values need a sign, and the letters only spell them
     ;; when they are not digits of RADIX; Chez's boundary is radix 18
     ;; for `inf.0' and radix 23 for `nan.0', where `i' and `n' stop
     ;; being digits.
     ((and (member unsigned '("inf.0" "nan.0"))
           signed
           (if (equal unsigned "inf.0") (<= radix 18) (<= radix 23)))
      (cons (if (equal unsigned "inf.0")
                (if neg (- 1.0e+INF) 1.0e+INF)
              0.0e+NaN)
            t))
     ;; Elisp's own spelling, kept so a double can round-trip through
     ;; the reader as well as through `number->string'.
     ((and (= radix 10)
           (string-match "\\`[0-9.]+e[+-]\\(inf\\|nan\\)\\'" unsigned))
      (cons (if (string-match-p "inf\\'" unsigned)
                (if neg (- 1.0e+INF) 1.0e+INF)
              0.0e+NaN)
            t))
     ((string-match-p "/" unsigned)
      (let ((parts (split-string unsigned "/" nil)))
        (when (= (length parts) 2)
          (let ((n (termlisp--parse-integer (nth 0 parts) radix))
                (d (termlisp--parse-integer (nth 1 parts) radix)))
            (when (and n d (not (zerop d)))
              (cons (termlisp--normalize-fraction (if neg (- n) n) d)
                    nil))))))
     (t
      (let ((parsed (termlisp--parse-ureal-exact unsigned radix)))
        (when parsed
          (let ((v (car parsed))
                (decimalp (cdr parsed)))
            (cons (cond
                   ((not neg) v)
                   ;; A decimal negative zero keeps its sign; an exact
                   ;; zero has none to keep.
                   ((and decimalp (numberp v) (zerop v)) -0.0)
                   ((integerp v) (- v))
                   ((and (consp v) (eq (car v) 'frac))
                    (termlisp--normalize-fraction (- (nth 1 v)) (nth 2 v)))
                   (t v))
                  decimalp))))))))

(defun termlisp--parse-real-component (s radix exactness allow-plus)
  "Parse S as one real component.
RADIX is the input radix, EXACTNESS is nil, `exact' or `inexact', and
ALLOW-PLUS admits a leading `+'.  Return the number or
`termlisp--not-a-number'."
  (if (or (null s)
          (and (not allow-plus)
               (string-prefix-p "+" s)
               (not (termlisp--signed-special-p s))))
      termlisp--not-a-number
    (let ((parsed (termlisp--parse-real-value s radix)))
      (if parsed
          (let ((value (car parsed))
                (decimalp (cdr parsed)))
            (if (and decimalp (= radix 10)
                     (not (eq exactness 'exact))
                     (not (termlisp--special-real-p value)))
                ;; Emacs rounds a decimal string to a double directly;
                ;; going through the exact rational would round twice
                ;; and could underflow a subnormal to zero.  A trailing
                ;; dot (`2.') comes back as an integer, so make the one
                ;; inexact value the decimal syntax denotes.
                (let ((v (string-to-number s)))
                  (if (and (integerp v) (string-match-p "\\." s))
                      (float v)
                    v))
              (or (termlisp--apply-exactness value decimalp exactness)
                  termlisp--not-a-number)))
        termlisp--not-a-number))))

(defun termlisp--complex-split (body)
  "Split complex BODY at its real/imaginary separator.
Return `(REAL . IMAG)' as strings, or nil when BODY has no internal
sign.  A sign after an exponent marker is part of the exponent, and a
sign at position zero is the sign of the whole token."
  (let ((i (1- (length body)))
        (split nil))
    (while (and (>= i 1) (not split))
      (let ((c (aref body i)))
        (when (and (memq c '(?+ ?-))
                   (not (memq (aref body (1- i)) '(?e ?E))))
          (setq split (cons (substring body 0 i) (substring body i)))))
      (setq i (1- i)))
    split))

(defun termlisp--number-prefixes (s)
  "Split leading `#' prefixes from S.
Return `(EXACTNESS RADIX BODY)' where RADIX is nil when no radix prefix
was given, or nil when a prefix is malformed."
  (let ((i 0) (n (length s)) (exactness nil) (radix nil) (ok t))
    (while (and ok (< i n) (eq (aref s i) ?#))
      (if (>= (1+ i) n)
          (setq ok nil)
        (let ((c (downcase (aref s (1+ i)))))
          (cond ((eq c ?e) (setq exactness 'exact))
                ((eq c ?i) (setq exactness 'inexact))
                ((memq c '(?b ?o ?d ?x))
                 (setq radix (cdr (assq c '((?b . 2) (?o . 8) (?d . 10) (?x . 16))))))
                (t (setq ok nil))))
        (setq i (+ i 2))))
    (when (and ok (< i n))
      (list exactness radix (substring s i)))))

(defun termlisp--parse-number-string (s &optional radix allow-plus)
  "Parse S as a number in RADIX, returning `termlisp--not-a-number' on failure.
ALLOW-PLUS admits a leading `+', which `string->number' does and a bare
reader atom does not."
  (let ((prefixes (termlisp--number-prefixes s)))
    (if (null prefixes)
        termlisp--not-a-number
      (let* ((exactness (nth 0 prefixes))
             (base (or (nth 1 prefixes) radix 10))
             (body (nth 2 prefixes))
             ;; Chez accepts a `|PREC' suffix on decimal input; the
             ;; tower has one inexact precision, so the suffix is
             ;; accepted and dropped.
             (body (if (string-match "\\`\\(.*\\)|[0-9]+\\'" body)
                       (match-string 1 body)
                     body))
             (n (length body)))
        (cond
         ((= n 0) termlisp--not-a-number)
         ;; A polar literal `M@A'.
         ((and (> n 1) (cl-position ?@ body :from-end t))
          (let* ((at (cl-position ?@ body :from-end t))
                 (mag (termlisp--parse-real-component
                       (substring body 0 at) base exactness t))
                 (ang (termlisp--parse-real-component
                       (substring body (1+ at)) base exactness t)))
            (if (or (eq mag termlisp--not-a-number)
                    (eq ang termlisp--not-a-number)
                    (eq exactness 'exact))
                termlisp--not-a-number
              (let* ((m (termlisp--to-inexact-value mag))
                     (a (termlisp--to-inexact-value ang))
                     (re (* m (cos a)))
                     (im (* m (sin a))))
                (termlisp--make-complex re im)))))
         ;; A rectangular complex literal; a bare `i' is an identifier.
         ;; In radix 19 and above `i' is a digit, so Chez reads the
         ;; token as a real number instead (and `1+2i' fails).
         ((and (> n 1) (<= base 18)
               (string-suffix-p "i" body) (not (equal body "i")))
          (let* ((without (substring body 0 (1- n)))
                 (split (cond ((equal without "+") (cons "0" "1"))
                              ((equal without "-") (cons "0" "-1"))
                              (t (termlisp--complex-split without)))))
            (if split
                (let ((re (termlisp--parse-real-component
                           (car split) base exactness t))
                      (im (cond ((equal (cdr split) "+") 1)
                                ((equal (cdr split) "-") -1)
                                (t (termlisp--parse-real-component
                                    (cdr split) base exactness t)))))
                  (if (or (eq re termlisp--not-a-number)
                          (eq im termlisp--not-a-number))
                      termlisp--not-a-number
                    (termlisp--make-complex re im)))
              (let ((im (termlisp--parse-real-component
                         without base exactness t)))
                (if (or (eq im termlisp--not-a-number)
                        ;; A bare coefficient such as `2i' is not R6RS
                        ;; number syntax; only a signed special may stand
                        ;; alone as the imaginary part.
                        (not (termlisp--signed-special-p without)))
                    termlisp--not-a-number
                  (termlisp--make-complex 0 im))))))
         (t (termlisp--parse-real-component body base exactness allow-plus)))))))

(defun termlisp--token->number (token)
  "Return the number TOKEN denotes, or `termlisp--not-a-number'.
Integers, decimals, exact rationals (`1/2'), radix prefixes (`#x10'),
the special values (`+inf.0', `+nan.0') and rectangular or polar
complex literals (`1+2i', `+i', `1@2') are understood.  A bare `i'
stays an identifier, and `+5' stays a symbol, as existing programs
depend on both."
  (if (equal token "i")
      termlisp--not-a-number
    (termlisp--parse-number-string token 10 nil)))

(defun termlisp--string->number (s &optional radix)
  "Parse S as a number, returning `termlisp--not-a-number' on failure.
This is the `string->number' grammar, which admits a leading `+' and,
when RADIX is given, the radix prefixes."
  (termlisp--parse-number-string s radix t))

(defun termlisp--read-atom ()
  "Read a number or symbol token at point."
  (let ((start (point)))
    (skip-chars-forward termlisp--reader-token-stop)
    (if (= start (point))
        (termlisp--reader-error "Unexpected character `%c'" (char-after))
      (let* ((token (buffer-substring-no-properties start (point)))
             (n (termlisp--token->number token)))
        (if (eq n termlisp--not-a-number)
            (intern token)
          n)))))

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
     ;; The reader has no general `#' dispatch, but the R6RS numeric
     ;; prefixes (`#e', `#i', `#b', `#o', `#d', `#x') are number syntax,
     ;; so a token that begins with one reads as a number.
     ((eq char ?#)
      (if (looking-at "#[eEiIxXoObBdD]")
          (termlisp--read-atom)
        (termlisp--reader-error
         "Unsupported reader syntax `#' (term-lisp has no vectors, records or character literals)")))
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
