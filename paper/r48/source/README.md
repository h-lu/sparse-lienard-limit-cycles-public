# Sparse Liénard R48: source and reproducibility

`main.tex` is the 28-page article; `portrait-proof.tex` is the two-page
proof supplement for the ordinary returns of the degree-26 example.
The degree-48, 18-term example is covered by `companion/`; the separate
degree-26 portrait is covered by `portrait26/`.

Run `bash replay.sh` from this directory to reproduce the reference
checks. To rebuild the figures and both PDFs, install the packages in
`requirements.txt`, plus pdfLaTeX, BibTeX, latexmk, ripgrep and Poppler.
Then run `bash reproduce.sh /path/to/new-directory`. Its destination
must not yet exist. Expected transcripts and numerical checksums are
included; they support the paper's stated analytical estimates, rather
than replacing them.
