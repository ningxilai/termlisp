;;; termlisp-numeric.el --- Exact arithmetic backend over Calc -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; The primitive arithmetic in `termlisp-builtins' works on native Elisp
;; numbers, which model Aldor's `Integer'/`DoubleFloat' and the fixed-width
;; machine integers.  Three domains are not representable that way: exact
;; rationals (`Fraction'), complex numbers (`Complex') and arbitrary
;; precision floats (`Float').  This module implements them on top of
;; Emacs Calc:
;;
;;   Fraction  a normalised Calc fraction `(frac NUM DEN)'
;;   Complex   a Calc rectangular complex     `(cplx RE IM)'
;;   Bigfloat  a normalised Calc bigfloat     `(float MANT EXPT)'
;;
;; Native values are handled by the ordinary Elisp operators, so the fast
;; path used by the corpus is untouched; `tl-exact-number-p' tells the two
;; apart.  Calc is an optional dependency, loaded lazily on the first
;; tower operation so that merely loading termlisp stays cheap.
;;
;; Using Calc as a library means carrying none of Calc's session state:
;; every entry point runs inside `tl-calc-pure', which pins the variables
;; a computation would otherwise read (progress chatter, angle mode,
;; exact-vs-float division, symbolic mode, working precision), so a
;; Calc-backed operation is a function of its arguments alone.  Calc's
;; inexact type is the bigfloat -- an Elisp float is not a Calc number --
;; so the bridge in this module moves doubles through their exact finite
;; decimal expansion.
;;
;; The type-directed Aldor lowering (`tl-aldor--exact-op-target') selects
;; these operations for the `Fraction'/`Complex' domains; nothing changes
;; for `Integer'/`DoubleFloat'/machine integers.

;;; Code:

(require 'cl-lib)
(require 'termlisp-base)
(require 'termlisp-builtins)

(declare-function math-add "calc" (a b))
(declare-function math-sub "calc" (a b))
(declare-function math-mul "calc" (a b))
(declare-function math-div "calc" (a b))
(declare-function math-normalize "calc" (a))
(declare-function math-make-float "calc" (m e))
(declare-function math-trunc "calc" (a))
(declare-function math-abs "calc-arith" (a))
(declare-function math-neg "calc" (a))
(declare-function math-floor "calc-misc" (a))
(declare-function math-ceiling "calc-arith" (a))
(declare-function math-round "calc-arith" (a))
(declare-function math-pow "calc-misc" (a b))
(declare-function math-equal "calc-ext" (a b))
(declare-function math-lessp "calc-ext" (a b))

;; Calc options honoured dynamically; declared here so the binds below are
;; dynamic under lexical-binding.
(defvar calc-prefer-frac)
(defvar calc-display-working-message)
(defvar calc-angle-mode)
(defvar calc-symbolic-mode)
(defvar calc-internal-prec)

(defun tl-calc-ensure ()
  "Load Calc and its extensions on first use.  Return non-nil.
`math-lessp' lives in `calc-ext', which Calc loads when the calculator
starts; a library user never starts it."
  (require 'calc)
  (require 'calc-ext))

(defmacro tl-calc-pure (prec &rest body)
  "Evaluate BODY as a pure Calc computation with pinned ambient state.
Calc reads session variables while computing; binding them all here in
one place is what lets this module promise that a Calc-backed operation
is a function of its arguments alone: no `Working...' chatter, radians,
exact results preferred, no symbolic mode, and the working precision
bound to PREC when PREC is non-nil (nil keeps Calc's default, 12
significant digits)."
  (declare (indent 1) (debug t))
  ;; The precision override lives in `calc-internal-prec''s own init:
  ;; a `let' binds in parallel, so init forms see only the enclosing
  ;; environment -- a sibling binding would still be void there.
  `(progn
     (tl-calc-ensure)
     (let ((calc-display-working-message nil)
           (calc-angle-mode 'rad)
           (calc-prefer-frac t)
           (calc-symbolic-mode nil)
           (calc-internal-prec (or ,prec calc-internal-prec)))
       ,@body)))

(defun tl-exact-number-p (x)
  "Return non-nil when X is a value of the Calc-backed tower.
A fraction (a `frac' cons), a complex (a `cplx' cons) or a bigfloat (a
`float' cons).  Native Elisp numbers stay on the fast path: Elisp
bignums are exact integers and Doubles are the `DoubleFloat' model."
  (and (consp x) (memq (car x) '(frac cplx float))))

(defun tl-number-literal-p (x)
  "Return non-nil when X is a tower number written by the reader.
The reader spells `1/2' as a `frac' cons and `1+2i' as a `cplx' cons.
Those conses are self-evaluating, so the evaluator and the type checker
both need to recognise them before they take the cons for an
application.  A bigfloat cons is not a literal: the reader has no
syntax for one, so `(float M E)' may remain an ordinary call."
  (and (consp x) (memq (car x) '(frac cplx))))

;;;; Fractions

(defun tl-fraction (n d)
  "Return the exact fraction N/D, normalised.
N and D are integers (a `Fraction' is over `Integer'); a non-integer
operand or a zero D signals `termlisp-eval-error'."
  (unless (and (integerp n) (integerp d))
    (signal 'termlisp-eval-error '("Fraction operands must be integers")))
  (when (zerop d)
    (signal 'termlisp-eval-error '("Division by zero constructing a Fraction")))
  (tl-calc-pure nil (math-normalize (list 'frac n d))))

(defun tl-fraction-p (x)
  "Return non-nil when X is an exact fraction."
  (and (consp x) (eq (car x) 'frac)))

(defun tl-fraction-numerator (x)
  "Return the numerator of the fraction X."
  (nth 1 x))

(defun tl-fraction-denominator (x)
  "Return the denominator of the fraction X."
  (nth 2 x))

;;;; Complex numbers

(defun tl-complex (re im)
  "Return the complex number with real part RE and imaginary part IM.
An Elisp float part is converted to the Calc bigfloat of its exact
value, so the result is a well-formed Calc value whatever the parts."
  (tl-calc-pure nil
    (math-normalize (list 'cplx (tl--to-calc re) (tl--to-calc im)))))

(defun tl-complex-p (x)
  "Return non-nil when X is a complex number."
  (and (consp x) (eq (car x) 'cplx)))

(defun tl-complex-real (x)
  "Return the real part of the complex number X."
  (nth 1 x))

(defun tl-complex-imag (x)
  "Return the imaginary part of the complex number X."
  (nth 2 x))

;;;; Bigfloats

(defun tl-bigfloat-p (x)
  "Return non-nil when X is a Calc bigfloat."
  (and (consp x) (eq (car x) 'float)))

(defun tl-bigfloat->string (x)
  "Render the bigfloat X as a decimal string.
A bigfloat is the finite decimal MANT times ten to the EXPT, so the
rendering is exact."
  (let ((m (nth 1 x)) (e (nth 2 x)))
    (if (zerop m)
        "0"
      (let* ((neg (< m 0))
             (digits (number-to-string (abs m)))
             (n (length digits)))
        (concat (if neg "-" "")
                (cond ((>= e 0)
                       (concat digits (make-string e ?0)))
                      ((<= (- e) n)
                       (let ((head (substring digits 0 (+ n e))))
                         (concat (if (zerop (length head)) "0" head) "."
                                 (substring digits (+ n e)))))
                      (t
                       (concat "0." (make-string (- (- e) n) ?0) digits))))))))

(defun tl-bigfloat (x prec)
  "Return X as a Calc bigfloat rounded to PREC significant digits.
X may be an integer, an Elisp float, a fraction or a bigfloat.  The
value is converted exactly where it is finite (an integer is whole, a
double's decimal expansion is finite, a bigfloat already carries its
digits) and PREC then rounds it: 12345 at PREC 2 is 1.2e4, and a
fraction divides at PREC, so an inexact quotient is carried to PREC
significant digits.  Normalisation strips trailing zeros, so a value
representable in fewer digits keeps the short form.  A complex X, a
non-finite float or a PREC below one signals `termlisp-eval-error'."
  (unless (and (integerp prec) (> prec 0))
    (signal 'termlisp-eval-error
            '("bigfloat precision must be a positive integer")))
  (when (tl-complex-p x)
    (signal 'termlisp-eval-error
            '("cannot convert a complex number to a bigfloat")))
  (tl-calc-pure prec
    (cond ((integerp x) (math-normalize (math-make-float x 0)))
          ((floatp x) (math-normalize (tl--double->bigfloat x)))
          ((tl-fraction-p x)
           (math-div (math-make-float (nth 1 x) 0) (nth 2 x)))
          ((tl-bigfloat-p x) (math-normalize x))
          (t (signal 'termlisp-eval-error
                     (list (format "bigfloat expects a number, got %S" x)))))))

;; The bigfloat owns its printed form (see `tl-value-printers'); the
;; renderers in `termlisp-builtins' and `termlisp-eval' consult it.
(add-to-list 'tl-value-printers (cons #'tl-bigfloat-p #'tl-bigfloat->string))

;;;; The Elisp-double bridge
;;
;; Calc's inexact type is the bigfloat; an Elisp float is not a Calc
;; number, and a Calc function that meets one dies of
;; `wrong-type-argument' (on Emacs 32, `(math-float 0.5)' is
;; `(car 0.5)').  A double is a finite decimal, so `format' prints its
;; exact expansion and parsing that expansion loses nothing.

(defun tl--double->bigfloat (x)
  "Return the exact value of the Elisp float X as a normalised bigfloat.
Signal `termlisp-eval-error' when X is not finite.  Normalisation runs
at a precision above any expansion, so it only strips trailing zeros."
  (cond ((= x 0.0) '(float 0 0))
        ((or (isnan x) (= (abs x) 1.0e+INF))
         (signal 'termlisp-eval-error
                 '("cannot build a bigfloat from a non-finite number")))
        (t
         (let* ((spec (format "%.1769e" x))
                (split (string-match "e" spec))
                (mant (substring spec 0 split))
                (exp10 (string-to-number (substring spec (1+ split))))
                (neg (string-prefix-p "-" mant))
                (digits (replace-regexp-in-string "[-.]" "" mant))
                (m (string-to-number digits)))
           (let ((calc-internal-prec (1+ (length digits))))
             (math-normalize
              (math-make-float (if neg (- m) m)
                               (- exp10 (1- (length digits))))))))))

(defun tl--to-calc (x)
  "Return X in a representation Calc's arithmetic accepts.
An Elisp float becomes the bigfloat of its exact value; integers,
fractions, complex numbers and bigfloats pass through unchanged."
  (if (floatp x) (tl--double->bigfloat x) x))

(defun tl--bigfloat->exact (x)
  "Return the exact fraction equal to the bigfloat X.
A bigfloat is a finite decimal, so M times ten to the EXPT is exactly
M divided by ten to the -EXPT while EXPT is negative."
  (let ((m (nth 1 x)) (e (nth 2 x)))
    (math-normalize
     (if (>= e 0)
         (list 'frac (* m (expt 10 e)) 1)
       (list 'frac m (expt 10 (- e)))))))

(defun tl--to-exact (x)
  "Return X as an exact Calc number: an integer or a fraction.
Doubles and bigfloats are finite decimals, so the conversion loses
nothing; integers and fractions are unchanged.  Comparisons run on
this form because Calc's own mixed bigfloat/fraction comparison
rounds instead of comparing exactly (on Emacs 32, `math-equal' of
0.1 and 1/10 is nil)."
  (cond ((floatp x) (tl--bigfloat->exact (tl--double->bigfloat x)))
        ((tl-bigfloat-p x) (tl--bigfloat->exact x))
        (t x)))

;;;; Arithmetic: dispatch to Calc when a tower operand is involved

(defun tl--exact-op (calc-op native-op a b)
  "Apply CALC-OP to A and B when either is on the tower, else NATIVE-OP.
An Elisp double operand is converted first, because Calc's inexact
type is the bigfloat; both operators are binary and no complex/real
ordering is implied."
  (if (or (tl-exact-number-p a) (tl-exact-number-p b))
      (tl-calc-pure nil (funcall calc-op (tl--to-calc a) (tl--to-calc b)))
    (funcall native-op a b)))

(defun tl-num-add (a b)
  "Add A and B, exactly when either is exact, natively otherwise."
  (tl--exact-op #'math-add #'+ a b))

(defun tl-num-sub (a b)
  "Subtract B from A, exactly when either is exact, natively otherwise."
  (tl--exact-op #'math-sub #'- a b))

(defun tl-num-mul (a b)
  "Multiply A and B, exactly when either is exact, natively otherwise."
  (tl--exact-op #'math-mul #'* a b))

(defun tl-num-div (a b)
  "Divide A by B exactly, as a fraction.
Used for the `Fraction'/`Complex' domains, where `/` is exact division.
An inexact operand (bigfloat or double) carries the quotient at Calc's
working precision (12 significant digits)."
  (when (tl-num-zero-p b)
    (signal 'termlisp-eval-error '("Division by zero")))
  (tl-calc-pure nil (math-div (tl--to-calc a) (tl--to-calc b))))

(defun tl-num-quo (a b)
  "Truncating integer quotient of A and B (Aldor `quo')."
  (if (or (tl-exact-number-p a) (tl-exact-number-p b))
      (tl-calc-pure nil (math-trunc (math-div (tl--to-calc a) (tl--to-calc b))))
    (truncate a b)))

(defun tl-num-zero-p (x)
  "Return non-nil when X is numerically zero."
  (cond ((tl-fraction-p x) (zerop (tl-fraction-numerator x)))
        ((tl-complex-p x) (and (tl-num-zero-p (tl-complex-real x))
                               (tl-num-zero-p (tl-complex-imag x))))
        ((tl-bigfloat-p x) (zerop (nth 1 x)))
        (t (and (numberp x) (zerop x)))))

(defun tl-num-less-p (a b)
  "Return non-nil when A is numerically less than B.
The order covers the whole tower across representations -- fractions,
bigfloats, doubles and integers compare by exact value -- because a
tower operand sends both sides to Calc as exact fractions.  A complex
operand has no order and signals `termlisp-eval-error'."
  (when (or (tl-complex-p a) (tl-complex-p b))
    (signal 'termlisp-eval-error '("Complex numbers have no order")))
  (if (and (numberp a) (numberp b))
      (< a b)
    (tl-calc-pure nil (math-lessp (tl--to-exact a) (tl--to-exact b)))))

;;;; R6RS-style predicates

(defun tl-num-number-p (x)
  "Return non-nil when X is a number in the R6RS tower.
An Elisp number is an exact integer or an inexact double; a `frac',
`cplx' or `float' cons is the Calc-backed exact fraction, complex
number or bigfloat."
  (or (numberp x) (tl-exact-number-p x)))

(defun tl-num-complex-p (x)
  "Return non-nil when X is a complex number.
Every number is complex in the R6RS tower, reals included."
  (tl-num-number-p x))

(defun tl-num-real-p (x)
  "Return non-nil when X is a real number.
A complex value is real exactly when its imaginary part is zero."
  (cond ((numberp x) t)
        ((tl-fraction-p x) t)
        ((tl-bigfloat-p x) t)
        ((tl-complex-p x) (tl-num-zero-p (nth 2 x)))
        (t nil)))

(defun tl--finite-double-p (x)
  "Return non-nil when X is a finite Elisp float."
  (and (floatp x)
       (not (or (isnan x) (= (abs x) 1.0e+INF)))))

(defun tl--bigfloat-integer-p (x)
  "Return non-nil when bigfloat X has no fractional part."
  (let ((m (nth 1 x))
        (e (nth 2 x)))
    (or (zerop m)
        (>= e 0)
        (zerop (mod m (expt 10 (- e)))))))

(defun tl-num-rational-p (x)
  "Return non-nil when X is a rational number.
Exact integers and fractions qualify, and so does a finite inexact
real: its decimal expansion is a rational value.  An infinity or NaN
is real but not rational."
  (cond ((integerp x) t)
        ((tl-fraction-p x) t)
        ((tl-bigfloat-p x) t)
        ((floatp x) (tl--finite-double-p x))
        ((tl-complex-p x)
         (and (tl-num-zero-p (nth 2 x))
              (tl-num-rational-p (nth 1 x))))
        (t nil)))

(defun tl-num-integer-p (x)
  "Return non-nil when X is an integer.
An inexact real whose value is whole is an integer, as R6RS says."
  (cond ((integerp x) t)
        ((tl-fraction-p x) (= 1 (nth 2 x)))
        ((tl-bigfloat-p x) (tl--bigfloat-integer-p x))
        ((floatp x) (and (tl--finite-double-p x) (= x (truncate x))))
        ((tl-complex-p x)
         (and (tl-num-zero-p (nth 2 x))
              (tl-num-integer-p (nth 1 x))))
        (t nil)))

(defun tl-num-exact-p (x)
  "Return non-nil when X is exact.
Exact values are integers, fractions, and complex numbers whose two
parts are both exact."
  (cond ((integerp x) t)
        ((tl-fraction-p x) t)
        ((tl-complex-p x)
         (and (tl-num-exact-p (nth 1 x))
              (tl-num-exact-p (nth 2 x))))
        (t nil)))

(defun tl-num-inexact-p (x)
  "Return non-nil when X is an inexact number."
  (and (tl-num-number-p x) (not (tl-num-exact-p x))))

;;;; R6RS-style accessors and conversions

(defun tl--num->exact (x)
  "Return the real number X as a Calc exact value (integer or fraction)."
  (cond ((integerp x) x)
        ((tl-fraction-p x) x)
        ((floatp x) (tl--bigfloat->exact (tl--double->bigfloat x)))
        ((tl-bigfloat-p x) (tl--bigfloat->exact x))
        (t (signal 'termlisp-type-error
                   (list (format "Expected a real number, got %S" x))))))

(defun tl--num->double (x)
  "Return the real number X as an Elisp double."
  (cond ((floatp x) x)
        ((integerp x) (float x))
        ((tl-fraction-p x) (/ (float (nth 1 x)) (float (nth 2 x))))
        ((tl-bigfloat-p x) (string-to-number (tl-bigfloat->string x)))
        (t (signal 'termlisp-type-error
                   (list (format "Expected a real number, got %S" x))))))

(defun tl-num-real-part (x)
  "Return the real part of the number X."
  (cond ((tl-complex-p x) (nth 1 x))
        ((tl-num-number-p x) x)
        (t (signal 'termlisp-type-error
                   (list (format "real-part expects a number, got %S" x))))))

(defun tl-num-imag-part (x)
  "Return the imaginary part of the number X."
  (cond ((tl-complex-p x) (nth 2 x))
        ((tl-num-real-p x) 0)
        (t (signal 'termlisp-type-error
                   (list (format "imag-part expects a number, got %S" x))))))

(defun tl--real->string (x)
  "Render the real number X in R6RS notation."
  (cond ((integerp x) (number-to-string x))
        ((tl-fraction-p x) (format "%d/%d" (nth 1 x) (nth 2 x)))
        ((tl-bigfloat-p x) (tl-bigfloat->string x))
        ((floatp x) (format "%s" x))
        (t (format "%S" x))))

(defun tl-complex->string (x)
  "Render the complex number X in R6RS notation.
A non-zero imaginary part is written with `i', a unit part as `+i' or
`-i', and a zero imaginary part leaves the real value alone."
  (let ((re (nth 1 x))
        (im (nth 2 x)))
    (cond
     ((tl-num-zero-p im) (tl--real->string re))
     ((tl-num-zero-p re)
      (let ((s (tl--real->string im)))
        (cond ((equal s "1") "+i")
              ((equal s "-1") "-i")
              ((string-prefix-p "-" s) (concat s "i"))
              (t (concat "+" s "i")))))
     (t
      (let ((s (tl--real->string im)))
        (concat (tl--real->string re)
                (cond ((equal s "1") "+i")
                      ((equal s "-1") "-i")
                      ((string-prefix-p "-" s) (concat s "i"))
                      (t (concat "+" s "i")))))))))

(add-to-list 'tl-value-printers (cons #'tl-fraction-p #'tl--real->string))
(add-to-list 'tl-value-printers (cons #'tl-complex-p #'tl-complex->string))

(defun tl--rational-components (x)
  "Return the numerator and denominator of the real number X.
The answer is `(NUMERATOR . DENOMINATOR)' with both parts exact
integers and the denominator positive."
  (cond ((integerp x) (cons x 1))
        ((tl-fraction-p x) (cons (nth 1 x) (nth 2 x)))
        ((or (floatp x) (tl-bigfloat-p x))
         (let ((e (tl--num->exact x)))
           (if (integerp e)
               (cons e 1)
             (cons (nth 1 e) (nth 2 e)))))
        (t (signal 'termlisp-type-error
                   (list (format "Expected a rational number, got %S" x))))))

(defun tl--check-rational (x name)
  "Signal unless X is rational; NAME names the caller in the message."
  (unless (tl-num-rational-p x)
    (signal 'termlisp-eval-error
            (list (format "%s expects a rational number, got %S" name x)))))

(defun tl-num-numerator (x)
  "Return the numerator of the rational number X.
The result is inexact when X is inexact, as R6RS specifies."
  (when (and (tl-complex-p x) (not (tl-num-zero-p (nth 2 x))))
    (signal 'termlisp-eval-error
            (list (format "numerator expects a real number, got %S" x))))
  (let* ((x (if (tl-complex-p x) (nth 1 x) x))
         (n (car (progn (tl--check-rational x 'numerator)
                        (tl--rational-components x)))))
    (if (tl-num-inexact-p x) (float n) n)))

(defun tl-num-denominator (x)
  "Return the denominator of the rational number X.
The result is inexact when X is inexact, as R6RS specifies."
  (when (and (tl-complex-p x) (not (tl-num-zero-p (nth 2 x))))
    (signal 'termlisp-eval-error
            (list (format "denominator expects a real number, got %S" x))))
  (let* ((x (if (tl-complex-p x) (nth 1 x) x))
         (d (cdr (progn (tl--check-rational x 'denominator)
                        (tl--rational-components x)))))
    (if (tl-num-inexact-p x) (float d) d)))

(defun tl-num-magnitude (x)
  "Return the magnitude (absolute value) of the number X."
  (cond ((tl-complex-p x) (tl-calc-pure nil (math-abs x)))
        ((tl-fraction-p x) (tl-calc-pure nil (math-abs x)))
        ((tl-bigfloat-p x) (tl-calc-pure nil (math-abs x)))
        ((numberp x) (abs x))
        (t (signal 'termlisp-type-error
                   (list (format "magnitude expects a number, got %S" x))))))

(defun tl-num-angle (x)
  "Return the angle of the number X in radians."
  (cond ((tl-complex-p x)
         (atan (tl--num->double (nth 2 x))
               (tl--num->double (nth 1 x))))
        ((tl-num-real-p x)
         (let ((d (tl--num->double x)))
           (if (< d 0) (atan 0.0 -1.0) (atan 0.0 1.0))))
        (t (signal 'termlisp-type-error
                   (list (format "angle expects a number, got %S" x))))))

(defun tl-num-exact (x)
  "Return X as an exact number.
A finite double or bigfloat becomes the exact fraction of its value; a
complex number converts both parts."
  (cond ((integerp x) x)
        ((tl-fraction-p x) x)
        ((floatp x) (tl--bigfloat->exact (tl--double->bigfloat x)))
        ((tl-bigfloat-p x) (tl--bigfloat->exact x))
        ((tl-complex-p x)
         (tl-complex (tl-num-exact (nth 1 x))
                     (tl-num-exact (nth 2 x))))
        (t (signal 'termlisp-type-error
                   (list (format "exact expects a number, got %S" x))))))

(defun tl-num-inexact (x)
  "Return X as an inexact number.
An exact integer or fraction becomes a double; a complex number
converts both parts."
  (cond ((floatp x) x)
        ((tl-bigfloat-p x) x)
        ((integerp x) (float x))
        ((tl-fraction-p x) (/ (float (nth 1 x)) (float (nth 2 x))))
        ((tl-complex-p x)
         (tl-complex (tl-num-inexact (nth 1 x))
                     (tl-num-inexact (nth 2 x))))
        (t (signal 'termlisp-type-error
                   (list (format "inexact expects a number, got %S" x))))))

(defun tl-num-make-polar (mag ang)
  "Return the complex number with magnitude MAG and angle ANG."
  (let* ((m (tl--num->double mag))
         (a (tl--num->double ang))
         (re (* m (cos a)))
         (im (* m (sin a))))
    (if (zerop im) re (tl-complex re im))))

;;;; R6RS-style arithmetic helpers

(defun tl-num-neg (x)
  "Return the negation of X."
  (cond ((tl-exact-number-p x)
         (tl-calc-pure nil (math-neg (tl--to-calc x))))
        ((numberp x) (- x))
        (t (signal 'termlisp-type-error
                   (list (format "Negation expects a number, got %S" x))))))

(defun tl-num-equal-p (a b)
  "Return non-nil when A and B are numerically equal.
The comparison crosses integer, fraction, double, bigfloat and complex
representations by value, so 1 and 1.0 are equal."
  (when (or (not (tl-num-number-p a)) (not (tl-num-number-p b)))
    (signal 'termlisp-type-error
            (list (format "Numeric equality expects numbers, got %S and %S"
                          a b))))
  (cond
   ((or (tl-complex-p a) (tl-complex-p b))
    (and (tl-num-equal-p (tl-num-real-part a) (tl-num-real-part b))
         (tl-num-equal-p (tl-num-imag-part a) (tl-num-imag-part b))))
   ((and (numberp a) (numberp b)) (= a b))
   (t (tl-calc-pure nil
        (math-equal (tl--num->exact a) (tl--num->exact b))))))

(defun tl-num-floor (x)
  "Return the largest integer no greater than X."
  (cond ((integerp x) x)
        ((floatp x) (floor x))
        ((tl-fraction-p x) (tl-calc-pure nil (math-floor x)))
        ((tl-bigfloat-p x) (tl-calc-pure nil (math-floor x)))
        (t (signal 'termlisp-type-error
                   (list (format "floor expects a real number, got %S" x))))))

(defun tl-num-ceiling (x)
  "Return the smallest integer no less than X."
  (cond ((integerp x) x)
        ((floatp x) (ceiling x))
        ((tl-fraction-p x) (tl-calc-pure nil (math-ceiling x)))
        ((tl-bigfloat-p x) (tl-calc-pure nil (math-ceiling x)))
        (t (signal 'termlisp-type-error
                   (list (format "ceiling expects a real number, got %S" x))))))

(defun tl-num-truncate (x)
  "Return X truncated toward zero."
  (cond ((integerp x) x)
        ((floatp x) (truncate x))
        ((tl-fraction-p x) (tl-calc-pure nil (math-trunc x)))
        ((tl-bigfloat-p x) (tl-calc-pure nil (math-trunc x)))
        (t (signal 'termlisp-type-error
                   (list (format "truncate expects a real number, got %S" x))))))

(defun tl-num-round (x)
  "Return X rounded to the nearest integer, halves to even."
  (cond ((integerp x) x)
        ((floatp x) (round x))
        ((tl-fraction-p x) (tl-calc-pure nil (math-round x)))
        ((tl-bigfloat-p x) (tl-calc-pure nil (math-round x)))
        (t (signal 'termlisp-type-error
                   (list (format "round expects a real number, got %S" x))))))

(defun tl-num-expt (a b)
  "Return A raised to the power B.
A non-negative integer exponent stays exact and native; any other
combination that needs the tower goes through Calc, so a negative
exponent of an exact integer is an exact fraction."
  (cond ((and (integerp a) (integerp b))
         (if (>= b 0)
             (expt a b)
           (tl-calc-pure nil (math-pow a b))))
        ((and (numberp a) (numberp b) (or (floatp a) (floatp b)))
         (expt a b))
        (t (tl-calc-pure nil (math-pow (tl--to-calc a) (tl--to-calc b))))))

(defun tl--integer-value (x name)
  "Return the exact integer value of X, or signal naming NAME."
  (unless (tl-num-integer-p x)
    (signal 'termlisp-type-error
            (list (format "%s expects an integer, got %S" name x))))
  (let ((e (tl-num-exact x)))
    (cond ((integerp e) e)
          ((tl-fraction-p e) (nth 1 e))
          (t (signal 'termlisp-type-error
                     (list (format "%s expects an integer, got %S"
                                   name x)))))))

;;;; Numeric string conversion

(defconst tl--radix-digits "0123456789abcdefghijklmnopqrstuvwxyz"
  "Digits used by `tl--int->radix'.")

(defun tl--int->radix (n radix)
  "Render the integer N in base RADIX (2 through 36)."
  (unless (and (integerp radix) (>= radix 2) (<= radix 36))
    (signal 'termlisp-eval-error
            (list (format "Radix must be an integer from 2 to 36, got %S"
                          radix))))
  (if (zerop n)
      "0"
    (let ((neg (< n 0))
          (n (abs n))
          (digits nil))
      (while (> n 0)
        (push (aref tl--radix-digits (mod n radix)) digits)
        (setq n (/ n radix)))
      (concat (if neg "-" "") (apply #'string digits)))))

(defun tl-num-number->string (x &optional radix)
  "Render the number X as a string, optionally in base RADIX."
  (setq radix (or radix 10))
  (cond ((tl-complex-p x) (tl-complex->string x))
        ((tl-fraction-p x)
         (if (= radix 10)
             (tl--real->string x)
           (concat (tl--int->radix (nth 1 x) radix)
                   "/" (tl--int->radix (nth 2 x) radix))))
        ((tl-bigfloat-p x) (tl-bigfloat->string x))
        ((integerp x) (tl--int->radix x radix))
        ((floatp x) (format "%s" x))
        (t (signal 'termlisp-type-error
                   (list (format "number->string expects a number, got %S"
                                 x))))))

(defun tl--parse-real (s &optional radix)
  "Parse S as a real number, returning `False' when it is not one."
  (setq radix (or radix 10))
  (cond
   ((string-match-p "\\`[+-]?[0-9]+\\'" s)
    (string-to-number s radix))
   ((string-match "\\`\\([+-]?\\)\\([0-9]+\\)/\\([0-9]+\\)\\'" s)
    (let ((n (string-to-number (concat (match-string 1 s)
                                       (match-string 2 s))
                               radix))
          (d (string-to-number (match-string 3 s) radix)))
      (if (zerop d) 'False (tl-fraction n d))))
   ((and (= radix 10)
         (string-match-p "\\`[+-]?\\([0-9]+\\.[0-9]*\\|[0-9]*\\.[0-9]+\\)\\([eE][-+]?[0-9]+\\)?\\'" s))
    (string-to-number s))
   (t 'False)))

(defun tl--parse-complex (s)
  "Parse S as a complex number, returning `False' when it is not one."
  (if (not (string-suffix-p "i" s))
      'False
    (let* ((body (substring s 0 (1- (length s))))
           (split nil))
      (if (or (equal body "") (equal body "+") (equal body "-"))
          (setq split (cons "0" (if (equal body "-") "-1" "1")))
        (let ((i (1- (length body))))
          (while (>= i 1)
            (let ((c (aref body i)))
              (when (and (memq c '(?+ ?-))
                         (not (memq (aref body (1- i)) '(?e ?E))))
                (setq split (cons (substring body 0 i)
                                  (substring body i))
                      i -1)))
            (setq i (1- i)))))
      (if split
          (let ((re (tl--parse-real (car split)))
                (im (cond ((equal (cdr split) "+") 1)
                          ((equal (cdr split) "-") -1)
                          (t (tl--parse-real (cdr split))))))
            (if (or (eq re 'False) (eq im 'False))
                'False
              (tl-complex re im)))
        (let ((im (tl--parse-real body)))
          (if (eq im 'False) 'False (tl-complex 0 im)))))))

(defun tl-num-string->number (s &optional radix)
  "Parse S as a number, returning `False' when it is not one.
Integers, fractions, decimal reals and rectangular complex numbers are
understood; RADIX defaults to ten."
  (setq radix (or radix 10))
  (or (let ((r (tl--parse-real s radix)))
        (and (not (eq r 'False)) r))
      (and (= radix 10) (tl--parse-complex s))
      'False))

;;;; Builtins

(defun tl--tower--arg (args name)
  "Check that ARGS holds exactly one argument, returning it.
NAME names the caller in the arity error.  The argument's type is left
to the caller, which is what distinguishes a predicate -- `number?' is
false of a string, not an error -- from an arithmetic operator."
  (tl-check-one-arg args name)
  (car args))

(defun tl--tower--one (args name)
  "Check that ARGS holds one number, returning it.  NAME names the caller."
  (let ((x (tl--tower--arg args name)))
    (unless (tl-num-number-p x)
      (signal 'termlisp-type-error
              (list (format "%s expects a number, got %S" name x))))
    x))

(defun tl--tower--numbers (args name)
  "Check that every element of ARGS is a tower number.
NAME names the caller in the first type error."
  (dolist (x args)
    (unless (tl-num-number-p x)
      (signal 'termlisp-type-error
              (list (format "%s expects numbers, got %S" name x)))))
  args)

(defun tl--tower--two (args name)
  "Check that ARGS holds two numbers, returning them as a cons.
NAME names the caller."
  (unless (= (length args) 2)
    (signal 'termlisp-type-error
            (list (format "%s expects 2 arguments, got %d"
                          name (length args)))))
  (tl--tower--numbers args name)
  (cons (nth 0 args) (nth 1 args)))

(defun tl--tower--fold-left (args init op)
  "Fold ARGS left-associatively with binary OP, starting from INIT."
  (let ((acc init))
    (dolist (x args acc)
      (setq acc (funcall op acc x)))))

(defun tl--tower--chain (args name test)
  "Return `True' when TEST holds for every adjacent pair in ARGS.
NAME names the caller in arity and type errors; TEST is the two-operand
predicate.  Scheme's comparison operators need at least two operands."
  (tl--tower--numbers args name)
  (when (< (length args) 2)
    (signal 'termlisp-type-error
            (list (format "%s expects at least 2 arguments" name))))
  (let ((ok t)
        (rest args))
    (while (and ok (cdr rest))
      (unless (funcall test (car rest) (cadr rest))
        (setq ok nil))
      (setq rest (cdr rest)))
    (tl-bool ok)))

(defun tl--tower--real (args name)
  "Check that ARGS holds one real number, returning it.
NAME names the caller."
  (let ((x (tl--tower--one args name)))
    (unless (tl-num-real-p x)
      (signal 'termlisp-type-error
              (list (format "%s expects a real number, got %S" name x))))
    x))

;; Constructors and the existing Calc-facing names.
(tl-register-builtin
 'tl-fraction
 (lambda (args) (tl-fraction (nth 0 args) (nth 1 args))))
(tl-register-builtin
 'tl-complex
 (lambda (args) (tl-complex (nth 0 args) (nth 1 args))))
(tl-register-builtin
 'make-rational
 (lambda (args) (tl-fraction (nth 0 args) (nth 1 args))))
(tl-register-builtin
 'make-rectangular
 (lambda (args) (tl-complex (nth 0 args) (nth 1 args))))
(tl-register-builtin
 'make-polar
 (lambda (args) (tl-num-make-polar (nth 0 args) (nth 1 args))))
(tl-register-builtin
 'tl-num-add (lambda (args) (tl-num-add (nth 0 args) (nth 1 args))))
(tl-register-builtin
 'tl-num-sub (lambda (args) (tl-num-sub (nth 0 args) (nth 1 args))))
(tl-register-builtin
 'tl-num-mul (lambda (args) (tl-num-mul (nth 0 args) (nth 1 args))))
(tl-register-builtin
 'tl-num-div (lambda (args) (tl-num-div (nth 0 args) (nth 1 args))))
(tl-register-builtin
 'tl-num-quo (lambda (args) (tl-num-quo (nth 0 args) (nth 1 args))))
(tl-register-builtin
 'tl-num-zero? (lambda (args) (tl-bool (tl-num-zero-p (nth 0 args)))))
(tl-register-builtin
 'tl-num-less? (lambda (args) (tl-bool (tl-num-less-p (nth 0 args) (nth 1 args)))))
(tl-register-builtin
 'tl-bigfloat (lambda (args) (tl-bigfloat (nth 0 args) (nth 1 args))))

;; The ordinary arithmetic operators, now over the whole tower.  The
;; fixnum fast path is `tl-num-*' at the bottom of the file, so these
;; registrations only widen what the same names already accepted.
;; Scheme-style variadic arithmetic.  Two operands stay the common
;; case; the folds and chains make a first-class operator (`foldl + ...')
;; and a direct n-ary call agree.
(tl-register-builtin
 '+
 (lambda (args)
   (tl--tower--numbers args '+)
   (tl--tower--fold-left args 0 #'tl-num-add)))
(tl-register-builtin
 '-
 (lambda (args)
   (tl--tower--numbers args '-)
   (cond ((null args)
          (signal 'termlisp-type-error '("- expects at least one argument")))
         ((null (cdr args)) (tl-num-neg (car args)))
         (t (tl--tower--fold-left (cdr args) (car args) #'tl-num-sub)))))
(tl-register-builtin
 '*
 (lambda (args)
   (tl--tower--numbers args '*)
   (tl--tower--fold-left args 1 #'tl-num-mul)))
(tl-register-builtin
 '/
 (lambda (args)
   (tl--tower--numbers args '/)
   (cond ((null args)
          (signal 'termlisp-type-error '("/ expects at least one argument")))
         ((null (cdr args)) (tl-num-div 1 (car args)))
         (t (tl--tower--fold-left (cdr args) (car args) #'tl-num-div)))))
(tl-register-builtin
 '<
 (lambda (args)
   (tl--tower--chain args '< #'tl-num-less-p)))
(tl-register-builtin
 '<=
 (lambda (args)
   (tl--tower--chain args '<= (lambda (a b) (not (tl-num-less-p b a))))))
(tl-register-builtin
 '>
 (lambda (args)
   (tl--tower--chain args '> (lambda (a b) (tl-num-less-p b a)))))
(tl-register-builtin
 '>=
 (lambda (args)
   (tl--tower--chain args '>= (lambda (a b) (not (tl-num-less-p a b))))))
(tl-register-builtin
 'num-eq
 (lambda (args)
   (unless (= (length args) 2)
     (signal 'termlisp-type-error
             (list (format "num-eq expects 2 arguments, got %d"
                           (length args)))))
   (let ((a (nth 0 args))
         (b (nth 1 args)))
     (tl-bool (if (and (tl-num-number-p a) (tl-num-number-p b))
                  (tl-num-equal-p a b)
                (tl-value-equal a b #'tl-force-or-identity))))))
(tl-register-builtin
 'zero?
 (lambda (args)
   (tl-bool (tl-num-zero-p (tl--tower--one args 'zero?)))))
(tl-register-builtin
 'even?
 (lambda (args)
   (tl-bool (zerop (mod (tl--integer-value
                         (tl--tower--one args 'even?)
                         'even?)
                        2)))))
(tl-register-builtin
 'odd?
 (lambda (args)
   (tl-bool (not (zerop (mod (tl--integer-value
                              (tl--tower--one args 'odd?)
                              'odd?)
                             2))))))
(tl-register-builtin
 '^
 (lambda (args)
   (let ((p (tl--tower--two args '^)))
     (tl-num-expt (car p) (cdr p)))))
(tl-register-builtin
 'expt
 (lambda (args)
   (let ((p (tl--tower--two args 'expt)))
     (tl-num-expt (car p) (cdr p)))))
(tl-register-builtin
 'floor
 (lambda (args) (tl-num-floor (tl--tower--real args 'floor))))
(tl-register-builtin
 'ceiling
 (lambda (args) (tl-num-ceiling (tl--tower--real args 'ceiling))))
(tl-register-builtin
 'round
 (lambda (args) (tl-num-round (tl--tower--real args 'round))))
(tl-register-builtin
 'truncate
 (lambda (args) (tl-num-truncate (tl--tower--real args 'truncate))))
;; `quo' is truncating integer division and `mod' floors; both keep
;; their native answers and gain the tower's exact operands.
(tl-register-builtin
 'quo
 (lambda (args)
   (let ((p (tl--tower--two args 'quo)))
     (when (tl-num-zero-p (cdr p))
       (signal 'termlisp-eval-error '("Division by zero")))
     (tl-num-quo (car p) (cdr p)))))
(tl-register-builtin
 'mod
 (lambda (args)
   (let ((p (tl--tower--two args 'mod)))
     (when (tl-num-zero-p (cdr p))
       (signal 'termlisp-eval-error '("Division by zero")))
     (tl-num-sub (car p)
                 (tl-num-mul (cdr p)
                             (tl-num-floor (tl-num-div (car p) (cdr p))))))))

;; R6RS predicates.
(tl-register-builtin
 'number?
 (lambda (args)
   (tl-bool (tl-num-number-p (tl--tower--arg args 'number?)))))
(tl-register-builtin
 'complex?
 (lambda (args)
   (tl-bool (tl-num-complex-p (tl--tower--arg args 'complex?)))))
(tl-register-builtin
 'real?
 (lambda (args)
   (tl-bool (tl-num-real-p (tl--tower--arg args 'real?)))))
(tl-register-builtin
 'rational?
 (lambda (args)
   (tl-bool (tl-num-rational-p (tl--tower--arg args 'rational?)))))
(tl-register-builtin
 'integer?
 (lambda (args)
   (tl-bool (tl-num-integer-p (tl--tower--arg args 'integer?)))))
(tl-register-builtin
 'exact?
 (lambda (args)
   (tl-bool (tl-num-exact-p (tl--tower--arg args 'exact?)))))
(tl-register-builtin
 'inexact?
 (lambda (args)
   (tl-bool (tl-num-inexact-p (tl--tower--arg args 'inexact?)))))
(tl-register-builtin
 'exact-integer?
 (lambda (args)
   (let ((x (tl--tower--arg args 'exact-integer?)))
     (tl-bool (and (tl-num-exact-p x) (tl-num-integer-p x))))))
(tl-register-builtin
 'nan?
 (lambda (args)
   (let ((x (tl--tower--arg args 'nan?)))
     (tl-bool (cond ((floatp x) (isnan x))
                    ((tl-complex-p x)
                     (or (and (floatp (nth 1 x)) (isnan (nth 1 x)))
                         (and (floatp (nth 2 x)) (isnan (nth 2 x)))))
                    (t nil))))))
(tl-register-builtin
 'infinite?
 (lambda (args)
   (let ((x (tl--tower--arg args 'infinite?)))
     (tl-bool (cond ((floatp x) (= (abs x) 1.0e+INF))
                    ((tl-complex-p x)
                     (or (and (floatp (nth 1 x))
                              (= (abs (nth 1 x)) 1.0e+INF))
                         (and (floatp (nth 2 x))
                              (= (abs (nth 2 x)) 1.0e+INF))))
                    (t nil))))))
(tl-register-builtin
 'finite?
 (lambda (args)
   (let ((x (tl--tower--arg args 'finite?)))
     (tl-bool (and (tl-num-number-p x)
                   (not (or (and (floatp x)
                                 (or (isnan x) (= (abs x) 1.0e+INF)))
                            (and (tl-complex-p x)
                                 (let ((re (nth 1 x)) (im (nth 2 x)))
                                   (or (and (floatp re)
                                            (or (isnan re)
                                                (= (abs re) 1.0e+INF)))
                                       (and (floatp im)
                                            (or (isnan im)
                                                (= (abs im) 1.0e+INF)))))))))))))

;; R6RS accessors and conversions.
(tl-register-builtin
 'real-part
 (lambda (args) (tl-num-real-part (tl--tower--one args 'real-part))))
(tl-register-builtin
 'imag-part
 (lambda (args) (tl-num-imag-part (tl--tower--one args 'imag-part))))
(tl-register-builtin
 'numerator
 (lambda (args) (tl-num-numerator (tl--tower--one args 'numerator))))
(tl-register-builtin
 'denominator
 (lambda (args) (tl-num-denominator (tl--tower--one args 'denominator))))
(tl-register-builtin
 'magnitude
 (lambda (args) (tl-num-magnitude (tl--tower--one args 'magnitude))))
(tl-register-builtin
 'angle
 (lambda (args) (tl-num-angle (tl--tower--one args 'angle))))
(tl-register-builtin
 'exact
 (lambda (args) (tl-num-exact (tl--tower--one args 'exact))))
(tl-register-builtin
 'inexact
 (lambda (args) (tl-num-inexact (tl--tower--one args 'inexact))))
(tl-register-builtin
 'exact->inexact
 (lambda (args) (tl-num-inexact (tl--tower--one args 'exact->inexact))))
(tl-register-builtin
 'inexact->exact
 (lambda (args) (tl-num-exact (tl--tower--one args 'inexact->exact))))

;; R6RS integer division and number strings.
(tl-register-builtin
 'quotient
 (lambda (args)
   (let ((p (tl--tower--two args 'quotient)))
     (when (tl-num-zero-p (cdr p))
       (signal 'termlisp-eval-error '("Division by zero")))
     (tl-num-quo (car p) (cdr p)))))
(tl-register-builtin
 'remainder
 (lambda (args)
   (let ((p (tl--tower--two args 'remainder)))
     (when (tl-num-zero-p (cdr p))
       (signal 'termlisp-eval-error '("Division by zero")))
     (tl-num-sub (car p)
                 (tl-num-mul (cdr p) (tl-num-quo (car p) (cdr p)))))))
(tl-register-builtin
 'modulo
 (lambda (args)
   (let ((p (tl--tower--two args 'modulo)))
     (when (tl-num-zero-p (cdr p))
       (signal 'termlisp-eval-error '("Division by zero")))
     (tl-num-sub (car p)
                 (tl-num-mul (cdr p)
                             (tl-num-floor (tl-num-div (car p) (cdr p))))))))
(tl-register-builtin
 'number->string
 (lambda (args)
   (unless (memq (length args) '(1 2))
     (signal 'termlisp-type-error
             (list (format "number->string expects 1 or 2 arguments, got %d"
                           (length args)))))
   (tl-num-number->string (nth 0 args) (nth 1 args))))
(tl-register-builtin
 'string->number
 (lambda (args)
   (unless (memq (length args) '(1 2))
     (signal 'termlisp-type-error
             (list (format "string->number expects 1 or 2 arguments, got %d"
                           (length args)))))
   (unless (stringp (nth 0 args))
     (signal 'termlisp-type-error
             (list (format "string->number expects a string, got %S"
                           (nth 0 args)))))
   (tl-num-string->number (nth 0 args) (nth 1 args))))

(provide 'termlisp-numeric)
;;; termlisp-numeric.el ends here
