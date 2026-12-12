#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
previous="$repo/artifact/dot-2026-12-12"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +PeriodicWord)
if [[ ${1:-} == --with-ledger ]]; then
  (cd "$repo"; lake build +PeriodicWordRealization; lake build +TwoCellDiagonalExtremal; lake build +DiagonalMultipleLanes)
fi
cp "$here/"*.lean "$build/"
if [[ ${1:-} == --with-ledger ]]; then
  cp "$previous/Front-Bprime/"{WhiteBarrier,BarrierTree,BarrierEscape,BarrierOdd,BP161WhiteBarrierEight,BP162SharpWidth,BP163TightStrip}.lean "$build/"
  cp "$previous/Layers/"{S120EdgeSquares,S121LayerCap}.lean "$build/"
fi
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
check() {
  local f
  for f in "$@"; do
    lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
    if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then return 1; fi
  done
}
check EastExcursionReplay EastExcursionTrace DiagonalCutPumping DiagonalStripVisits DiagonalStripPeriodicity DiagonalHighwayReduction AuditStrip
if [[ ${1:-} == --with-ledger ]]; then
  check WhiteBarrier BarrierTree BarrierEscape BarrierOdd BP161WhiteBarrierEight BP162SharpWidth BP163TightStrip
  check TightBoundaryColumns S120EdgeSquares S121LayerCap S122ExtremalLedger S123MinimalStripLedger audit_S122ExtremalLedger audit_S123MinimalStripLedger
fi
