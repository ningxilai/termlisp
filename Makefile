EMACS ?= emacs

LOAD_PATH = -L .

.PHONY: compile clean

compile: clean
	$(EMACS) -Q --batch $(LOAD_PATH) -f batch-byte-compile termlisp*.el

clean:
	rm -f *.elc
