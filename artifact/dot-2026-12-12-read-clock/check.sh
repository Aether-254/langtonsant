#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
strip="$repo/artifact/dot-2026-12-12-strip"
board="$repo/artifact/dot-2026-12-12-board-trace"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +PeriodicGrowthResidue +Symmetry)
cp "$strip/DiagonalStripVisits.lean" "$board/"{BoardTraceResidue,BoardTraceDistance,BoardTraceDecode}.lean "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in DiagonalStripVisits BoardTraceResidue BoardTraceDistance BoardTraceDecode FlipLedger SiteClock SixteenClock MaxClock ReadTimes ClockExample ClockCumulative ClockSplit ClockTorsion ClockCriterion ClockCross ClockMasks ClockCost AuditReadClock; do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
cmp AuditReadClock.log "$here/axioms-read-clock.txt"
