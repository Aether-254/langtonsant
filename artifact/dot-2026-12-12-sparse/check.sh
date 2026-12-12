#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
returns="$repo/artifact/dot-2026-12-12-returns"
strip="$repo/artifact/dot-2026-12-12-strip"
axial="$repo/artifact/dot-2026-12-12-axial-escape"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +Symmetry)
cp "$strip/DiagonalStripVisits.lean" "$axial/"{AxialCurrent,AxialRectangle}.lean "$build/"
cp "$returns/"{ReturnNeighbors,ReturnRectangles,ReturnRows}.lean "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in ReturnNeighbors ReturnRectangles ReturnRows DiagonalStripVisits AxialCurrent AxialRectangle ReturnAveraging ReturnSparse ReturnHoles ReturnCaps AuditSparse; do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
