#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
: "${1:?Pass the absolute Lean path for TraceHull and GapDetector.}"
(cd "$here"; sha256sum -c SHA256SUMS.txt)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cp "$here/"*.lean "$out/"
cd "$out"
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
for f in PaletteEdge PaletteCorners PaletteSeparation PaletteCount PaletteRates FrontierPalette; do
  lean -j1 -M1700 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  cmp "$here/axioms-$f.txt" "$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log"
done
