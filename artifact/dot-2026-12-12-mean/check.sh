#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
base="$repo/artifact/dot-2026-12-12"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +DiagonalMultipleLanes +RootTail +PeriodicWordReduction)
cp "$base/Layers/"{S120EdgeSquares,S121LayerCap}.lean "$build/"
cp "$base-strip/"{S122ExtremalLedger,EastExcursionReplay,EastExcursionTrace,DiagonalCutPumping,DiagonalStripVisits,DiagonalStripPeriodicity}.lean "$build/"
cp "$base-incidence/"Incidence{Square,Rays,Charge,Flux,Envelope,Period}.lean "$build/"
cp "$base-motif/"Motif*.lean "$base-effective/"Diagonal*.lean "$build/"
cp "$base-geometry/"{DiagonalStripGeometricCandidates,DiagonalStripExactClassification}.lean "$build/"
cp "$base-fresh/"Fresh*.lean "$base-primitive/"Fresh*.lean "$build/"
cp "$base-record-search/"Search{Frame,Seed,Node,Prune,Scan,Correct}.lean "$here/"Mean*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for m in S120EdgeSquares S121LayerCap S122ExtremalLedger \
  IncidenceSquare IncidenceRays IncidenceCharge IncidenceFlux IncidenceEnvelope IncidencePeriod \
  MotifReturn MotifHistory MotifPotential MotifVerifier MotifTable MotifStep MotifTotals MotifEnvelope MotifPeriod MotifGrowth \
  EastExcursionReplay EastExcursionTrace DiagonalCutPumping DiagonalStripVisits DiagonalStripPeriodicity \
  DiagonalCutDriftBound DiagonalColumnPeriodBound DiagonalTwoWallVisits DiagonalStripEffectiveDrift DiagonalStripFiniteCandidates \
  FreshDepth FreshConeKernel FreshConeData FreshConeBlock{0..7} FreshConeTable FreshConeSound \
  FreshEntries FreshMultiset FreshBound FreshFlux FreshPeriod \
  DiagonalStripGeometricCandidates DiagonalStripExactClassification FreshRoot FreshProjection FreshClassification FreshCompact \
  SearchFrame SearchSeed SearchNode SearchPrune SearchScan SearchCorrect \
  MeanFrame MeanKraft MeanLetters MeanCharge MeanCuts MeanMinimal MeanBounds MeanGrowth MeanSearch MeanAudit; do
  lean -j1 -M1536 -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$m.log"; then exit 1; fi
done
if [[ -f "$here/axioms.txt" ]]; then
  diff -u "$here/axioms.txt" MeanAudit.log
fi
