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
cp "$base-discovery-collar/"{SnowCollarIndex,SnowCollarEntry}.lean "$build/"
cp "$base-discovery-rebate-band/"{SnowRebateMass,SnowRebateBand}.lean "$build/"
cp "$base-discovery-rebate/"{SnowRebatePrice,SnowRebateBound,SnowRebateFinal}.lean "$build/"
cp "$base-discovery-tariff/"SnowTariff.lean "$build/"
cp "$base-discovery-glaze/"SnowGlaze.lean "$build/"
cp "$base-turning-rails/"{SnowPlay,SnowRatchet}.lean "$build/"
cp "$base-discovery-fare-active/"SnowFareActive.lean "$build/"
cp "$base-discovery-terminal/"{SnowTerminal,SnowEnvelope}.lean "$build/"
cp "$base-discovery-harbor/"{SnowHarborMix,SnowHarbor}.lean "$build/"
cp "$base-discovery-surf/"SnowSurf.lean "$build/"
cp "$base-discovery-jetty/"SnowJetty.lean "$build/"
cp "$base-discovery-twin/"{SnowTwinRecord,SnowTwinMirror,SnowTwinJoin,SnowTwinAxes,SnowTwinSplice}.lean "$build/"
cp "$base-discovery-turn-arm/"SnowTurnArm.lean "$build/"
cp "$base-discovery-pier/"{SnowPierArm,SnowPierRail}.lean "$build/"
cp "$base-discovery-breakwater/"SnowBreakwater.lean "$build/"
cp "$base-discovery-sounding/"SnowSounding.lean "$build/"
cp "$base-discovery-beacon/"SnowBeacon.lean "$build/"
cp "$base-discovery-ladder/"SnowLadder.lean "$build/"
cp "$base-discovery-coast/"SnowLadderPrice.lean "$build/"
cp "$base-discovery-diagram/"SnowDiagram.lean "$build/"
cp "$base-discovery-pylon/"SnowPylon.lean "$build/"
cp "$base-discovery-weave/"SnowWeave.lean "$build/"
cp "$base-discovery-fare-horizon/"{SnowFareWord,SnowFareSearch,SnowFareHorizon}.lean "$build/"
cp "$base-discovery-skyline/"{SnowSkylineBounds,SnowSkyline}.lean "$build/"
cp "$base-discovery-shore/"{SnowShore,SnowShoreCompare}.lean "$build/"
cp "$base-discovery-spill/"SnowSpill.lean "$build/"
cp "$base-discovery-cape/"SnowCape.lean "$build/"
cp "$base-discovery-wake/"{SnowWake,SnowWakeWindow}.lean "$build/"
cp "$base-discovery-windward/"SnowWindward.lean "$build/"
cp "$base-discovery-squall/"{SnowSquall,SnowSquallFixed}.lean "$build/"
cp "$base-discovery-gust/"SnowGust.lean "$build/"
cp "$base-discovery-shoal/"{SnowShoal,SnowShoalRate,SnowShoalContact}.lean "$build/"
cp "$base-discovery-breaker/"{SnowBreaker,SnowBreakerHalf,SnowBreakerSharp}.lean "$build/"
cp "$base-discovery-tiller/"{SnowTiller,SnowTillerCarry,SnowTillerCharge,SnowTillerWindow,SnowTillerOpen,SnowTillerSharp}.lean "$build/"
cp "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in EastExcursionReplay EastExcursionTrace DiagonalCutPumping DiagonalStripVisits \
  DiagonalStripPeriodicity DiagonalCutDriftBound DiagonalColumnPeriodBound \
  DiagonalTwoWallVisits DiagonalStripEffectiveDrift DiagonalStripFiniteCandidates \
  ObliqueRank ObliqueVisits ObliqueColumns ObliqueEdges ObliqueAlphabet ObliquePadding \
  ObliquePump ObliqueTail ObliqueTube ObliqueCriterion ObliqueGrid ObliqueOrientation \
  ChordInspect ChordDecision ChordReady ChordTripod CanonicalClock ReadHorizon LastPortal InkHull PortalGrowth RadiusChoices FreshVolume SnowCheck SnowGate SnowHail SnowRail SnowStrip SnowWindCut SnowWindChord SnowWindPotential SnowWindPhysical SnowCompassBalance SnowCompassEnds SnowCompassFinal SnowStream SnowLoop SnowLoopSplice SnowErasure SnowSigned SnowErased SnowSpiral SnowFare SnowThirteen SnowExtraRepeat SnowCollarIndex SnowCollarEntry SnowRebateMass SnowRebateBand SnowRebatePrice SnowRebateBound SnowRebateFinal SnowTariff SnowGlaze SnowPlay SnowRatchet SnowFareActive SnowTerminal SnowEnvelope SnowHarborMix SnowHarbor SnowSurf SnowJetty SnowTwinRecord SnowTwinMirror SnowTwinJoin SnowTwinAxes SnowTwinSplice SnowTurnArm SnowPierArm SnowPierRail SnowBreakwater SnowSounding SnowBeacon SnowLadder SnowLadderPrice SnowDiagram SnowPylon SnowWeave SnowFareWord SnowFareSearch SnowFareHorizon SnowSkylineBounds SnowSkyline SnowShore SnowShoreCompare SnowSpill SnowCape SnowWake SnowWakeWindow SnowWindward SnowSquall SnowSquallFixed SnowGust SnowShoal SnowShoalRate SnowShoalContact SnowBreaker SnowBreakerHalf SnowBreakerSharp SnowTiller SnowTillerCarry SnowTillerCharge SnowTillerWindow SnowTillerOpen SnowTillerSharp SnowStrait SnowStraitContact SnowStraitIff SnowStraitTies
do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
cat SnowStrait.log SnowStraitContact.log SnowStraitIff.log SnowStraitTies.log >result.log
grep -E 'depends on axioms:|does not depend on any axioms|^ (propext,|Classical\.choice,|Quot\.sound\])$' result.log >checked.txt
diff -u "$here/axioms.txt" checked.txt
diff -u "$here/axioms.txt" result.log
