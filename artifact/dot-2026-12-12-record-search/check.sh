#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
base="$repo/artifact/dot-2026-12-12"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +RootTail +PeriodicWordReduction)
cp "$base-strip/"{EastExcursionReplay,EastExcursionTrace,DiagonalCutPumping,DiagonalStripVisits,DiagonalStripPeriodicity}.lean "$build/"
cp "$base-effective/"Diagonal*.lean "$build/"
cp "$base-geometry/"{DiagonalStripGeometricCandidates,DiagonalStripExactClassification}.lean "$build/"
cp "$base-fresh/"Fresh*.lean "$base-primitive/"Fresh*.lean "$here/"Search*.lean "$build/"
cp "$base/Front-Bprime/"{WhiteBarrier,BarrierTree,BarrierEscape,BarrierOdd,BP161WhiteBarrierEight,BP162SharpWidth,BP163TightStrip}.lean "$build/"
cp "$base-ports/"{Corner,TightRecordPorts}.lean "$build/"
cp "$base-nested-ports/"{Nesting,NestedTable7,NestedTable8,NestedTable9,NestedTables,TightFreshFront}.lean "$build/"
cp "$base-prefix-quotient/"Prefix*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for m in EastExcursionReplay EastExcursionTrace DiagonalCutPumping DiagonalStripVisits DiagonalStripPeriodicity \
  DiagonalCutDriftBound DiagonalColumnPeriodBound DiagonalTwoWallVisits DiagonalStripEffectiveDrift DiagonalStripFiniteCandidates \
  FreshDepth FreshConeKernel FreshConeData FreshConeBlock{0..7} FreshConeTable FreshConeSound \
  FreshEntries FreshMultiset FreshBound FreshFlux FreshPeriod \
  DiagonalStripGeometricCandidates DiagonalStripExactClassification FreshRoot FreshProjection FreshClassification FreshCompact \
  WhiteBarrier BarrierTree BarrierEscape BarrierOdd BP161WhiteBarrierEight BP162SharpWidth BP163TightStrip \
  Corner TightRecordPorts Nesting NestedTable7 NestedTable8 NestedTable9 NestedTables TightFreshFront \
  PrefixBoard PrefixTables PrefixTail PrefixBounds \
  SearchFrame SearchSeed SearchNode SearchPrune SearchScan SearchCorrect SearchQuotient SearchExamples; do
  lean -j1 -M1536 -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$m.log"; then exit 1; fi
done
