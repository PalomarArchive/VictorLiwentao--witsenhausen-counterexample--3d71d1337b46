#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3; do
    pdflatex -halt-on-error -interaction=nonstopmode -no-shell-escape \
        -output-directory="$out" witsenhausen.tex > "$out/pass.log" || {
            cat "$out/pass.log"
            exit 1
        }
done
if grep -E 'Warning:|Overfull|undefined references' "$out/witsenhausen.log" | grep -v '^Package epstopdf Warning: Shell escape feature is not enabled.'; then
    exit 1
fi
cp "$out/witsenhausen.pdf" witsenhausen.pdf
