#!/bin/sh
# Run from any directory. Both the diagram and the article are built from source.
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp Figure_1.tex preprint.tex "$tmp/"
(
    cd "$tmp"
    tectonic -X compile Figure_1.tex
    tectonic -X compile --keep-logs preprint.tex
    if grep -Ei 'Overfull|undefined references|multiply defined|Missing character:|Font Warning|LaTeX Warning:' preprint.log; then
        exit 1
    fi
)
cp "$tmp/preprint.pdf" preprint.pdf
