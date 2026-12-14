#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
returns="$repo/artifact/dot-2026-12-12-returns"
traffic="$repo/artifact/dot-2026-12-12-traffic"
strip="$repo/artifact/dot-2026-12-12-strip"
axial="$repo/artifact/dot-2026-12-12-axial-escape"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +Symmetry)
cp "$returns/"{ReturnNeighbors,ReturnRectangles,ReturnRows}.lean \
   "$traffic/"{ReturnParticles,ReturnTraffic,ReturnPressure}.lean \
   "$strip/DiagonalStripVisits.lean" "$axial/AxialCurrent.lean" "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in ReturnNeighbors ReturnRectangles ReturnRows ReturnParticles ReturnTraffic ReturnPressure \
  DiagonalStripVisits AxialCurrent ReturnDrops ReturnShore ReturnRain ReturnPort ReturnLeak ReturnPeaks AuditReturnShore; do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
cmp AuditReturnShore.log "$here/axioms-return-shore.txt"
