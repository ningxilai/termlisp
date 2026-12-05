EMACS ?= emacs

LOAD_PATH = -L . -L test

.PHONY: test compile clean

test: clean
	$(EMACS) -Q --batch $(LOAD_PATH) -l test/aldor-test.el \
	  -f ert-run-tests-batch-and-exit

compile: clean
	$(EMACS) -Q --batch $(LOAD_PATH) -f batch-byte-compile termlisp*.el

clean:
	rm -f *.elc test/*.elc
