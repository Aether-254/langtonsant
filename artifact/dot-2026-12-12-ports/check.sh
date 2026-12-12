#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
bp="$repo/artifact/dot-2026-12-12/Front-Bprime"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +PeriodicWordRealization +TwoCellDiagonalExtremal)
cp "$bp/"{WhiteBarrier,BarrierTree,BarrierEscape,BarrierOdd,BP161WhiteBarrierEight,BP162SharpWidth,BP163TightStrip}.lean "$build/"
cp "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in WhiteBarrier BarrierTree BarrierEscape BarrierOdd BP161WhiteBarrierEight BP162SharpWidth BP163TightStrip Corner TightRecordPorts; do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
diff -u "$here/axioms-TightRecordPorts.txt" TightRecordPorts.log
