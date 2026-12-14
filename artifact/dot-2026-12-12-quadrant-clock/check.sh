#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
strip="$repo/artifact/dot-2026-12-12-strip"
board="$repo/artifact/dot-2026-12-12-board-trace"
current="$repo/artifact/dot-2026-12-12-axial-escape"
previous="$repo/artifact/dot-2026-12-12-read-clock"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +PeriodicGrowthResidue +Symmetry)
cp "$strip/DiagonalStripVisits.lean" "$board/"{BoardTraceResidue,BoardTraceDistance,BoardTraceDecode}.lean "$current/AxialCurrent.lean" "$previous/"{FlipLedger,SiteClock,SixteenClock,ReadTimes}.lean "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in DiagonalStripVisits BoardTraceResidue BoardTraceDistance BoardTraceDecode AxialCurrent FlipLedger SiteClock SixteenClock ReadTimes QuarterTick QuarterGrid QuarterTurns QuarterPrice QuarterFill QuarterExamples AuditQuadrant; do
  lean -j1 -M1900 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
cmp AuditQuadrant.log "$here/axioms-quadrant.txt"
