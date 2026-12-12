#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
base="$repo/artifact/dot-2026-12-12"
build=$(mktemp -d); trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +Symmetry +UnitDiagonal +PeriodicWordRealization)
cp "$base-front-flux/FrontFlux.lean" "$base-strip-retreat/"{StripTile,StripPair,StripPalette,StripRetreat}.lean "$build/"
cp "$base-front-clock/FrontClockSearch.lean" "$base-refined-clock/"{RefinedClockSearch,RefinedClockCertificate,RefinedClock}.lean "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean" LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
for f in FrontFlux StripTile StripPair StripPalette StripRetreat StripLadder   FrontClockSearch RefinedClockSearch RefinedClockCertificate RefinedClock RecordRetreat; do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean"
done
for f in StripLadder RecordRetreat; do
  lean -j1 -M1536 -DwarningAsError=true "Audit$f.lean" | tee actual.log
  ! grep -Eq 'sorryAx|ofReduceBool' actual.log
  diff -u "$here/axioms-$f.txt" actual.log
done
