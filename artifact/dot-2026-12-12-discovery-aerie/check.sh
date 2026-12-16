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
cp "$base-discovery-winding/"SnowWindCut.lean "$build/"
cp "$base-discovery-winding/"SnowWindChord.lean "$build/"
cp "$base-discovery-winding/"SnowWindPotential.lean "$build/"
cp "$base-discovery-winding/"SnowWindPhysical.lean "$build/"
cp "$base-discovery-compass/"SnowCompassBalance.lean "$build/"
cp "$base-discovery-compass/"SnowCompassEnds.lean "$build/"
cp "$base-discovery-compass/"SnowCompassFinal.lean "$build/"
cp "$base-discovery-stream/"SnowStream.lean "$build/"
cp "$base-discovery-loop/"SnowLoop.lean "$build/"
cp "$base-discovery-loop/"SnowLoopSplice.lean "$build/"
cp "$base-discovery-erasure/"SnowErasure.lean "$build/"
cp "$base-discovery-erasure/"SnowSigned.lean "$build/"
cp "$base-discovery-erasure/"SnowErased.lean "$build/"
cp "$base-discovery-spiral/"SnowSpiral.lean "$build/"
cp "$base-discovery-fare/"SnowFare.lean "$build/"
cp "$base-discovery-thirteen/"SnowThirteen.lean "$build/"
cp "$base-discovery-four-fifths/"SnowExtraRepeat.lean "$build/"
cp "$base-discovery-four-fifths/"SnowFourFifths.lean "$build/"
cp "$base-discovery-seven-ninths/"SnowOpeningDebt.lean "$build/"
cp "$base-discovery-seven-ninths/"SnowSevenNinths.lean "$build/"
cp "$base-discovery-fare-active/"SnowFareActive.lean "$build/"
cp "$base-discovery-tariff/"SnowTariff.lean "$build/"
cp "$base-discovery-glaze/"SnowGlaze.lean "$build/"
cp "$base-turning-rails/"SnowPlay.lean "$build/"
cp "$base-turning-rails/"SnowRatchet.lean "$build/"
cp "$base-discovery-center/"SnowCenter.lean "$build/"
cp "$base-discovery-offsets/"SnowOffsets.lean "$build/"
cp "$base-discovery-sixth/"SnowOne.lean "$build/"
cp "$base-discovery-sixth/"SnowBend.lean "$build/"
cp "$base-discovery-sixth/"SnowFourteen.lean "$build/"
cp "$base-discovery-roster/"SnowThree.lean "$build/"
cp "$base-discovery-roster/"SnowRoster.lean "$build/"
cp "$base-discovery-rise/"SnowRise.lean "$build/"
cp "$base-discovery-rise/"SnowRisePrice.lean "$build/"
cp "$base-discovery-rise/"SnowRiseTie.lean "$build/"
cp "$base-discovery-square/"SnowSquare.lean "$build/"
cp "$base-discovery-square/"SnowSupport.lean "$build/"
cp "$base-discovery-square/"SnowRisePlus.lean "$build/"
cp "$base-discovery-tiny/"SnowTiny.lean "$build/"
cp "$base-discovery-tiny/"SnowTinySquare.lean "$build/"
cp "$base-discovery-tiny/"SnowTinyStems.lean "$build/"
cp "$base-discovery-tiny/"SnowTinyPrice.lean "$build/"
cp "$base-discovery-tiny/"SnowTinyChart.lean "$build/"
cp "$base-discovery-tiny/"SnowTinySplice.lean "$build/"
cp "$base-discovery-terminal/"SnowTerminal.lean "$build/"
cp "$base-discovery-terminal/"SnowEnvelope.lean "$build/"
cp "$base-discovery-helix/"SnowHelix.lean "$build/"
cp "$base-discovery-helix/"SnowHelixPrice.lean "$build/"
cp "$base-discovery-helix/"SnowHelixFace.lean "$build/"
cp "$base-discovery-twin/"SnowTwinRecord.lean "$build/"
cp "$base-discovery-twin/"SnowTwinMirror.lean "$build/"
cp "$base-discovery-twin/"SnowTwinJoin.lean "$build/"
cp "$base-discovery-twin/"SnowTwinAxes.lean "$build/"
cp "$base-discovery-twin/"SnowTwinSplice.lean "$build/"
cp "$base-discovery-twin/"SnowTwinFamily.lean "$build/"
cp "$base-discovery-twin-chart/"SnowTwinChart.lean "$build/"
cp "$base-discovery-palm/"SnowPalm.lean "$build/"
cp "$base-discovery-clear/"SnowClearTight.lean "$build/"
cp "$base-discovery-clear/"SnowClearCorner.lean "$build/"
cp "$base-discovery-clear/"SnowClearLeaf.lean "$build/"
cp "$base-discovery-clear/"SnowClear.lean "$build/"
cp "$base-discovery-plume/"SnowPlume.lean "$build/"
cp "$base-discovery-perch/"SnowPinnedCount.lean "$build/"
cp "$base-discovery-perch/"SnowPerch.lean "$build/"
cp "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in EastExcursionReplay EastExcursionTrace DiagonalCutPumping DiagonalStripVisits \
  DiagonalStripPeriodicity DiagonalCutDriftBound DiagonalColumnPeriodBound \
  DiagonalTwoWallVisits DiagonalStripEffectiveDrift DiagonalStripFiniteCandidates \
  ObliqueRank ObliqueVisits ObliqueColumns ObliqueEdges ObliqueAlphabet ObliquePadding \
  ObliquePump ObliqueTail ObliqueTube ObliqueCriterion ObliqueGrid ObliqueOrientation \
  ChordInspect ChordDecision ChordReady ChordTripod CanonicalClock ReadHorizon LastPortal InkHull PortalGrowth RadiusChoices FreshVolume SnowCheck SnowGate SnowHail SnowRail SnowStrip SnowWindCut SnowWindChord SnowWindPotential SnowWindPhysical SnowCompassBalance SnowCompassEnds SnowCompassFinal SnowStream SnowLoop SnowLoopSplice SnowErasure SnowSigned SnowErased SnowSpiral SnowFare SnowThirteen SnowExtraRepeat SnowFourFifths SnowOpeningDebt SnowSevenNinths SnowFareActive SnowTariff SnowGlaze SnowPlay SnowRatchet SnowCenter SnowOffsets SnowOne SnowBend SnowFourteen SnowThree SnowRoster SnowRise SnowRisePrice SnowRiseTie SnowSquare SnowSupport SnowRisePlus SnowTiny SnowTinySquare SnowTinyStems SnowTinyPrice SnowTinyChart SnowTinySplice SnowTerminal SnowEnvelope SnowHelix SnowHelixPrice SnowHelixFace SnowTwinRecord SnowTwinMirror SnowTwinJoin SnowTwinAxes SnowTwinSplice SnowTwinFamily SnowTwinChart SnowPalm SnowClearTight SnowClearCorner SnowClearLeaf SnowClear SnowPlume SnowPinnedCount SnowPerch SnowAerie
do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
cat SnowAerie.log >result.log
grep -E 'depends on axioms:|does not depend on any axioms|^ (propext,|Classical\.choice,|Quot\.sound\])$' result.log >checked.txt
diff -u "$here/axioms.txt" checked.txt
diff -u "$here/axioms.txt" result.log
