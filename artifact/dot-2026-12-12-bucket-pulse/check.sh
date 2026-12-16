#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
base="$repo/artifact/dot-2026-12-12"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$here"; sha256sum --check --quiet SHA256SUMS.txt)
(cd "$repo"; lake build +PeriodicGrowthResidue +PeriodicWord +EntranceChecker +StandardHighway +BoundedMemory +DelayedHighway +Symmetry)
cp "$base-strip/"{EastExcursionReplay,EastExcursionTrace,DiagonalCutPumping,DiagonalStripVisits,DiagonalStripPeriodicity}.lean "$build/"
cp "$base-effective/"{DiagonalCutDriftBound,DiagonalColumnPeriodBound,DiagonalTwoWallVisits,DiagonalStripEffectiveDrift,DiagonalStripFiniteCandidates}.lean "$build/"
cp "$base-oblique/"Oblique*.lean "$build/"
cp "$base-chord-decision/"*.lean "$build/"
cp "$base-chord-tripod/"ChordTripod.lean "$build/"
cp "$base-canonical-clock/"CanonicalClock.lean "$build/"
cp "$base-generic-read-horizon/"ReadHorizon.lean "$build/"
cp "$base-last-portal/"LastPortal.lean "$build/"
cp "$base-ink-hull/"InkHull.lean "$build/"
cp "$base-radius-choices/"RadiusChoices.lean "$build/"
cp "$base-portal-growth/"PortalGrowth.lean "$build/"
cp "$base-lasso-review/"LassoReview.lean "$build/"
cp "$base-lasso-seed/"LassoSeed.lean "$build/"
cp "$base-lasso-fit/"LassoFit.lean "$build/"
cp "$base-lasso-inventory/"LassoInventory.lean "$build/"
cp "$base-fresh-volume/"*.lean "$build/"
cp "$base-lasso-census/"LassoCensus.lean "$build/"
cp "$base-bucket-prefix/"BucketPrefix.lean "$build/"
cp "$base-bucket-forecast/"BucketForecast.lean "$build/"
cp "$base-bucket-bands/"BucketBands.lean "$build/"
cp "$base-parity-overlap/"PulseOverlap.lean "$build/"
cp "$base-parity-growth/"PulseGrowth.lean "$build/"
cp "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in EastExcursionReplay EastExcursionTrace DiagonalCutPumping DiagonalStripVisits \
  DiagonalStripPeriodicity DiagonalCutDriftBound DiagonalColumnPeriodBound \
  DiagonalTwoWallVisits DiagonalStripEffectiveDrift DiagonalStripFiniteCandidates \
  ObliqueRank ObliqueVisits ObliqueColumns ObliqueEdges ObliqueAlphabet ObliquePadding \
  ObliquePump ObliqueTail ObliqueTube ObliqueCriterion ObliqueGrid ObliqueOrientation \
  ChordInspect ChordDecision ChordReady ChordTripod CanonicalClock ReadHorizon LastPortal InkHull RadiusChoices PortalGrowth LassoReview LassoSeed LassoFit LassoInventory FreshVolume FreshPrice LassoCensus BucketPrefix BucketForecast BucketBands PulseOverlap PulseGrowth BucketPulse
do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
cat BucketPulse.log >result.log
grep -E 'depends on axioms:|does not depend on any axioms' result.log >checked.txt
grep -vE 'depends on axioms:|does not depend on any axioms' result.log >runtime.txt
diff -u "$here/axioms.txt" checked.txt
diff -u "$here/runtime.txt" runtime.txt
