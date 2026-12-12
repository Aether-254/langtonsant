#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
previous="$repo/artifact/dot-2026-12-12-strip"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +RootTail +PeriodicWordReduction)
cp "$here/"*.lean "$build/"
cp "$repo/artifact/dot-2026-12-12-effective/"Diagonal*.lean "$build/"
cp "$repo/artifact/dot-2026-12-12-geometry/"{DiagonalStripGeometricCandidates,DiagonalStripExactClassification}.lean "$build/"
cp "$repo/artifact/dot-2026-12-12-fresh/"Fresh*.lean "$build/"
cp "$previous/"{EastExcursionReplay,EastExcursionTrace,DiagonalCutPumping,DiagonalStripVisits,DiagonalStripPeriodicity}.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in EastExcursionReplay EastExcursionTrace DiagonalCutPumping DiagonalStripVisits DiagonalStripPeriodicity DiagonalCutDriftBound DiagonalColumnPeriodBound DiagonalTwoWallVisits DiagonalStripEffectiveDrift DiagonalStripFiniteCandidates \
  FreshDepth FreshConeKernel FreshConeData FreshConeBlock{0..7} FreshConeTable FreshConeSound \
  FreshEntries FreshMultiset FreshBound FreshFlux FreshPeriod \
  DiagonalStripGeometricCandidates DiagonalStripExactClassification \
  FreshRoot FreshProjection FreshClassification FreshCompact smoke; do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
