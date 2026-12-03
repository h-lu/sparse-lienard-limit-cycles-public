# Build the R62 manuscript

With pdfLaTeX, BibTeX, latexmk, Latin Modern, and the standard AMS, TikZ and
natbib packages installed, run from this directory:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

This generates `main.pdf`. The vector file for Figure 1 is included; the
other figures are drawn directly in LaTeX. The manuscript build does not
run the Lean proof checker. For formal verification, see the
[Lean proof guide](../../../formalization/README.md).
