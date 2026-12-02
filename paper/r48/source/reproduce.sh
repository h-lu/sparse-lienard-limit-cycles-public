#!/usr/bin/env bash
# Build a complete working copy from source, recomputing its figures and certificates.
set -euo pipefail
dest=${1:?usage: bash reproduce.sh NEW_DIRECTORY [SOURCE_DIRECTORY [R46|R47|R48]]}
src=$(cd -- "${2:-$(dirname -- "$0")}" && pwd -P)
revision=${3:-R48}
case "$revision" in R46|R47|R48) ;; *) exit 2 ;; esac
mkdir -- "$dest"
cd -- "$dest"
export MPLBACKEND=Agg MPLCONFIGDIR="$PWD/.matplotlib"
mkdir figures portrait26
cp -a "$src"/{main.tex,portrait-proof.tex,tex,companion,replay.sh} .
cp "$src"/figures/*.py figures/
cp "$src"/portrait26/{*.py,*.md,replay.sh,replay.txt,SHA256SUMS} portrait26/

bash replay.sh > replay.out
cat companion/replay-320.txt companion/rational-depths.txt portrait26/replay.txt > expected.out
cmp expected.out replay.out
(cd companion && sha256sum -c --quiet SHA256SUMS)
(cd portrait26 && sha256sum -c --quiet SHA256SUMS)
python3 -B figures/two-valley-roadmap.py
python3 -B figures/rising-arc-loss.py
for drawing in figures/*.pdf; do cmp "$drawing" "$src/$drawing"; done

flags=(-norc -pdf -interaction=nonstopmode -halt-on-error -file-line-error)
latexmk "${flags[@]}" main.tex > main.build
latexmk "${flags[@]}" portrait-proof.tex > portrait-proof.build
if rg -ni 'warning([ :]|--)|overfull|underfull|missing character:|undefined (references|citations)|^!' \
    main.log portrait-proof.log main.blg; then exit 1; fi
article=Sparse-Lienard-Positive-Valleys-$revision.pdf
supplement=Sparse-Lienard-$revision-portrait-proof.pdf
cp main.pdf "$article"
cp portrait-proof.pdf "$supplement"
for pdf in "$article" "$supplement"; do
    if [[ -f "$src/$pdf" ]]; then cmp "$pdf" "$src/$pdf"; fi
    pdfinfo "$pdf" | rg '^(Pages|Page size):'
    sha256sum "$pdf"
done
wc -l replay.out
