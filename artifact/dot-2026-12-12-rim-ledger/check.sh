#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
bp="$repo/artifact/dot-2026-12-12/Front-Bprime"
layers="$repo/artifact/dot-2026-12-12/Layers"
strip="$repo/artifact/dot-2026-12-12-strip"
ports="$repo/artifact/dot-2026-12-12-ports"
nested="$repo/artifact/dot-2026-12-12-nested-ports"
cyclic="$repo/artifact/dot-2026-12-12-cyclic-front"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +DualFrontCountermodel +TwoCellDiagonalExtremal +DiagonalMultipleLanes)
cp "$bp/"{WhiteBarrier,BarrierTree,BarrierEscape,BarrierOdd,BP161WhiteBarrierEight,BP162SharpWidth,BP163TightStrip}.lean "$build/"
cp "$ports/"{Corner,TightRecordPorts}.lean "$nested/"{Nesting,NestedTable7,NestedTable8,NestedTable9,NestedTables,TightFreshFront}.lean "$build/"
cp "$cyclic/CyclicFrontPorts.lean" "$layers/"{S120EdgeSquares,S121LayerCap}.lean "$strip/S122ExtremalLedger.lean" "$here/FrontRimLedger.lean" "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in WhiteBarrier BarrierTree BarrierEscape BarrierOdd BP161WhiteBarrierEight BP162SharpWidth BP163TightStrip Corner TightRecordPorts Nesting NestedTable7 NestedTable8 NestedTable9 NestedTables TightFreshFront CyclicFrontPorts S120EdgeSquares S121LayerCap S122ExtremalLedger FrontRimLedger; do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
diff -u "$here/axioms-FrontRimLedger.txt" FrontRimLedger.log
