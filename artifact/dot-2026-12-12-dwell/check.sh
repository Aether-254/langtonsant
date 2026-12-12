#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
base="$repo/artifact/dot-2026-12-12"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +DiagonalMultipleLanes)
cp "$base/Layers/"{S120EdgeSquares,S121LayerCap}.lean "$build/"
cp "$base-strip/S122ExtremalLedger.lean" "$build/"
cp "$base-incidence/"Incidence{Square,Rays,Charge,Flux,Envelope,Period}.lean "$build/"
cp "$base-motif/"Motif{Return,History,Potential,Verifier,Table,Step,Totals,Envelope,Period,Growth}.lean "$build/"
cp "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in S120EdgeSquares S121LayerCap S122ExtremalLedger \
  IncidenceSquare IncidenceRays IncidenceCharge IncidenceFlux \
  IncidenceEnvelope IncidencePeriod MotifReturn MotifHistory MotifPotential \
  MotifVerifier MotifTable MotifStep MotifTotals MotifEnvelope MotifPeriod MotifGrowth \
  DwellReturn DwellHistory DwellAccount DwellSize DwellCredit DwellLedger DwellLayer \
  DwellTraffic DwellSegment DwellGrowth DwellPair DwellPaint DwellRational DwellAudit
do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
if [[ -f "$here/axioms.txt" ]]; then
  diff -u "$here/axioms.txt" DwellAudit.log
fi
