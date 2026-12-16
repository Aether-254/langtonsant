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
(cd "$repo"; lake build +PeriodicWord +EntranceChecker +StandardHighway +BoundedMemory +DelayedHighway +Symmetry)
cp "$base-strip/"{EastExcursionReplay,EastExcursionTrace,DiagonalCutPumping,DiagonalStripVisits,DiagonalStripPeriodicity}.lean "$build/"
cp "$base-effective/"{DiagonalCutDriftBound,DiagonalColumnPeriodBound,DiagonalTwoWallVisits,DiagonalStripEffectiveDrift,DiagonalStripFiniteCandidates}.lean "$build/"
cp "$base-oblique/"Oblique*.lean "$build/"
cp "$base-chord-decision/"*.lean "$build/"
cp "$base-chord-tripod/"ChordTripod.lean "$build/"
cp "$base-canonical-clock/"CanonicalClock.lean "$build/"
cp "$base-generic-read-horizon/"ReadHorizon.lean "$build/"
cp "$base-last-portal/"LastPortal.lean "$build/"
cp "$base-ink-hull/"InkHull.lean "$build/"
cp "$base-portal-growth/"PortalGrowth.lean "$build/"
cp "$base-radius-choices/"RadiusChoices.lean "$build/"
cp "$base-fresh-volume/"FreshVolume.lean "$build/"
cp "$base-white-discovery/"SnowCheck.lean "$build/"
cp "$base-late-discovery/"SnowGate.lean "$build/"
cp "$base-discovery-reserve/"SnowHail.lean "$build/"
cp "$base-discovery-rails/"SnowRail.lean "$build/"
cp "$base-discovery-price/"SnowStrip.lean "$build/"
cp "$base-discovery-tariff/"SnowTariff.lean "$build/"
cp "$base-discovery-glaze/"SnowGlaze.lean "$build/"
cp "$base-turning-rails/"SnowPlay.lean "$build/"
cp "$base-turning-rails/"SnowRatchet.lean "$build/"
cp "$base-discovery-center/"SnowCenter.lean "$build/"
cp "$base-discovery-offsets/"SnowOffsets.lean "$build/"
cp "$base-discovery-sixth/"SnowOne.lean "$build/"
cp "$base-discovery-square/"SnowSquare.lean "$build/"
cp "$base-discovery-spiral/"SnowSpiral.lean "$build/"
cp "$base-discovery-terminal/"SnowTerminal.lean "$build/"
cp "$base-discovery-twin/"SnowTwinRecord.lean "$build/"
cp "$base-discovery-twin/"SnowTwinMirror.lean "$build/"
cp "$base-discovery-twin/"SnowTwinJoin.lean "$build/"
cp "$base-discovery-twin/"SnowTwinAxes.lean "$build/"
cp "$base-discovery-twin/"SnowTwinSplice.lean "$build/"
cp "$base-discovery-twin/"SnowTwinFamily.lean "$build/"
cp "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in EastExcursionReplay EastExcursionTrace DiagonalCutPumping DiagonalStripVisits \
  DiagonalStripPeriodicity DiagonalCutDriftBound DiagonalColumnPeriodBound \
  DiagonalTwoWallVisits DiagonalStripEffectiveDrift DiagonalStripFiniteCandidates \
  ObliqueRank ObliqueVisits ObliqueColumns ObliqueEdges ObliqueAlphabet ObliquePadding \
  ObliquePump ObliqueTail ObliqueTube ObliqueCriterion ObliqueGrid ObliqueOrientation \
  ChordInspect ChordDecision ChordReady ChordTripod CanonicalClock ReadHorizon LastPortal InkHull PortalGrowth RadiusChoices FreshVolume SnowCheck SnowGate SnowHail SnowRail SnowStrip SnowTariff SnowGlaze SnowPlay SnowRatchet SnowCenter SnowOffsets SnowOne SnowSquare SnowSpiral SnowTerminal SnowTwinRecord SnowTwinMirror SnowTwinJoin SnowTwinAxes SnowTwinSplice SnowTwinFamily SnowClearTight SnowClearCorner SnowClearLeaf SnowClear
do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
cat SnowClearTight.log SnowClearCorner.log SnowClearLeaf.log SnowClear.log >result.log
grep -E 'depends on axioms:|does not depend on any axioms|^ (propext,|Classical\.choice,|Quot\.sound\])$' result.log >checked.txt
diff -u "$here/axioms.txt" checked.txt
diff -u "$here/axioms.txt" result.log
