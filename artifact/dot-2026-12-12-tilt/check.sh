#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
base="$repo/artifact/dot-2026-12-12"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +PeriodicWordReduction +UnitDiagonalExtremal)
cp "$base-strip/"{EastExcursionReplay,EastExcursionTrace,DiagonalCutPumping,DiagonalStripVisits,DiagonalStripPeriodicity}.lean "$build/"
cp "$base-effective/"{DiagonalCutDriftBound,DiagonalColumnPeriodBound,DiagonalTwoWallVisits,DiagonalStripEffectiveDrift,DiagonalStripFiniteCandidates}.lean "$build/"
cp "$base-oblique/"Oblique{Rank,Visits,Columns,Edges,Alphabet,Padding,Pump,Tail,Tube,Criterion,Grid,Orientation,Chords,Examples}.lean "$build/"
cp "$base-shapes/"Shape{Samples,Trace,Candidates,Standard,Tube,Chords,Cone,Normal,Unequal,Reduction}.lean "$build/"
cp "$base/Front-Bprime/"{WhiteBarrier,BarrierTree,BP161WhiteBarrierEight}.lean "$build/"
cp "$base/Case-II/Structural100FreshWedge.lean" "$build/"
cp "$here/"*.lean "$build/"
cd "$build"
cp "$here/tilt_mask.py" .
python3 tilt_mask.py
sha256sum -c "$here/generated-SHA256SUMS.txt"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in EastExcursionReplay EastExcursionTrace DiagonalCutPumping DiagonalStripVisits \
  DiagonalStripPeriodicity DiagonalCutDriftBound DiagonalColumnPeriodBound \
  DiagonalTwoWallVisits DiagonalStripEffectiveDrift DiagonalStripFiniteCandidates \
  ObliqueRank ObliqueVisits ObliqueColumns ObliqueEdges ObliqueAlphabet ObliquePadding \
  ObliquePump ObliqueTail ObliqueTube ObliqueCriterion ObliqueGrid ObliqueOrientation \
  ObliqueChords ObliqueExamples \
  ShapeSamples ShapeTrace ShapeCandidates ShapeStandard ShapeTube ShapeChords \
  ShapeCone ShapeNormal ShapeUnequal ShapeReduction \
  WhiteBarrier BarrierTree BP161WhiteBarrierEight Structural100FreshWedge \
  TiltMask TiltView TiltTrim TiltBarrier TiltLocal TiltPlacement TiltNormal TiltTests TiltAudit
do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
if [[ -f "$here/axioms.txt" ]]; then
  diff -u "$here/axioms.txt" TiltAudit.log
fi
