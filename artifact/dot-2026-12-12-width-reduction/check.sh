#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
base="$repo/artifact/dot-2026-12-12-width-ten"
paired="$repo/artifact/dot-2026-12-12-paired-replay"
roster="$repo/artifact/dot-2026-12-12-roster"
strip="$repo/artifact/dot-2026-12-12-strip"
passage="$repo/artifact/dot-2026-12-12-passage"
speed="$repo/artifact/dot-2026-12-12-speed"
bp="$repo/artifact/dot-2026-12-12/Front-Bprime"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +PeriodicWordRealization +TwoCellDiagonalExtremal +BallisticGeneral)
cp "$strip/"{EastExcursionReplay,EastExcursionTrace,DiagonalCutPumping,DiagonalStripVisits,DiagonalStripPeriodicity}.lean "$build/"
cp "$bp/"{WhiteBarrier,BarrierTree,BarrierEscape,BarrierOdd,BP161WhiteBarrierEight,BP162SharpWidth,BP163TightStrip}.lean "$build/"
cp "$base/"{TenMask,TenSeed,TenFrontier,TenClosure,TenClassification}.lean "$build/"
cp "$paired/"{TenPair,TenWay,TenFastPair}.lean "$build/"
cp "$roster/"{TenBits,TenBuckets,TenRoster,TenRosterSound,TenRosterChunks,TenRosterPack}.lean "$build/"
cp "$passage/FinitePassage.lean" "$speed/"*.lean "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in EastExcursionReplay EastExcursionTrace DiagonalCutPumping DiagonalStripVisits DiagonalStripPeriodicity WhiteBarrier BarrierTree BarrierEscape BarrierOdd BP161WhiteBarrierEight BP162SharpWidth BP163TightStrip TenMask TenSeed TenFrontier TenClosure TenClassification TenPair TenWay TenFastPair TenBits TenBuckets TenRoster TenRosterSound TenRosterChunks TenRosterPack FinitePassage PassageSpacing PassagePacking PassageSpeedTrigger PassageUpperSpeed WidthTenConjecture TenRosterLocal; do
  lean -j1 -M2048 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
