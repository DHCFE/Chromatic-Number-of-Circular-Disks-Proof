#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p ../.build/paper
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=../.build/paper disk-five.tex
cp ../.build/paper/disk-five.pdf disk-five.pdf
