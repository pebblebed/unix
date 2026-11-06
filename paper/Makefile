# Copyright 2026 Pebblebed Management Company, LLC.
# Self-contained article build; independent of the kernel Makefile.
LATEXMK ?= $(if $(wildcard /Library/TeX/texbin/latexmk),/Library/TeX/texbin/latexmk,latexmk)
TAR ?= tar
# MacTeX/BasicTeX may be installed before a fresh shell picks up its PATH.
ifneq ($(wildcard /Library/TeX/texbin),)
export PATH := $(PATH):/Library/TeX/texbin
endif
OUT := build
TEX := main.tex preamble.tex abstract.tex introduction.tex machine.tex \
       constructions.tex proofs.tex emission.tex case-studies.tex \
       evaluation.tex related-work.tex discussion.tex conclusion.tex

.DEFAULT_GOAL := pdf
.PHONY: pdf arxiv clean

pdf: $(OUT)/main.pdf

$(OUT)/main.pdf: $(TEX) references.bib Makefile
	@command -v $(LATEXMK) >/dev/null 2>&1 || { \
	  printf '%s\n' 'Missing latexmk. Install a TeX distribution with pdfLaTeX and BibTeX; see README.md.' >&2; exit 1; }
	$(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error -file-line-error -outdir=$(OUT) main.tex

# Bundle source and the generated .bbl, so arXiv need not run BibTeX.
# This packages the draft as it stands; it does not remove outline text.
arxiv: pdf
	$(TAR) -czf $(OUT)/leanix-arxiv.tar.gz $(TEX) references.bib -C $(OUT) main.bbl

clean:
	@if test -d $(OUT); then $(LATEXMK) -C -outdir=$(OUT) main.tex; fi
