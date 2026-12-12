#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
strip="$repo/artifact/dot-2026-12-12-strip"
passage="$repo/artifact/dot-2026-12-12-passage"
speed="$repo/artifact/dot-2026-12-12-speed"
windows="$repo/artifact/dot-2026-12-12-windows"
slabs="$repo/artifact/dot-2026-12-12-slabs"
axial="$repo/artifact/dot-2026-12-12-axial-escape"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +BallisticGeneral)
cp "$strip/"{EastExcursionReplay,EastExcursionTrace,DiagonalCutPumping,DiagonalStripVisits,DiagonalStripPeriodicity,DiagonalHighwayReduction}.lean "$build/"
cp "$speed/"{PassageSpacing,PassagePacking,PassageSpeedTrigger,PassageUpperSpeed}.lean "$build/"
cp "$slabs/"{PassageSlabs,PassageThinSlabs,PassageSlabAxes,PassageObliqueTube}.lean "$build/"
cp "$axial/"{AxialCurrent,AxialRectangle,AxialEscape}.lean "$build/"
cp "$windows/PassageBursts.lean" "$passage/FinitePassage.lean" "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in EastExcursionReplay EastExcursionTrace DiagonalCutPumping DiagonalStripVisits DiagonalStripPeriodicity DiagonalHighwayReduction FinitePassage PassageSpacing PassagePacking PassageSpeedTrigger PassageUpperSpeed PassageBursts PassageSlabs PassageThinSlabs PassageSlabAxes PassageObliqueTube AxialCurrent AxialRectangle AxialEscape PassageEntropy PassageHotRows PassageFiber PassageSlope PassageSteep AuditFibers; do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
