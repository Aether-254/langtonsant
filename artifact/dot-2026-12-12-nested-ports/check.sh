#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
bp="$repo/artifact/dot-2026-12-12/Front-Bprime"
ports="$repo/artifact/dot-2026-12-12-ports"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +PeriodicWordRealization +TwoCellDiagonalExtremal)
cp "$bp/"{WhiteBarrier,BarrierTree,BarrierEscape,BarrierOdd,BP161WhiteBarrierEight,BP162SharpWidth,BP163TightStrip}.lean "$build/"
cp "$ports/"{Corner,TightRecordPorts}.lean "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in WhiteBarrier BarrierTree BarrierEscape BarrierOdd BP161WhiteBarrierEight BP162SharpWidth BP163TightStrip Corner TightRecordPorts Nesting NestedTable7 NestedTable8 NestedTable9 NestedTables TightFreshFront; do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
lean -j1 -M1536 -DwarningAsError=true AuditFreshFront.lean | tee axioms.actual
! grep -Eq 'sorryAx|ofReduceBool' axioms.actual
diff -u "$here/axioms-FreshFront.txt" axioms.actual
