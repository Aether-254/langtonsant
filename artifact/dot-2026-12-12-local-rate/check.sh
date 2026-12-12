#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
strip="$repo/artifact/dot-2026-12-12-strip"
passage="$repo/artifact/dot-2026-12-12-passage"
speed="$repo/artifact/dot-2026-12-12-speed"
hull="$repo/artifact/dot-2026-12-12-hull"
windows="$repo/artifact/dot-2026-12-12-windows"
slabs="$repo/artifact/dot-2026-12-12-slabs"
rate="$repo/artifact/dot-2026-12-12-rate"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +BallisticGeneral)
cp "$strip/"{EastExcursionReplay,EastExcursionTrace,DiagonalCutPumping,DiagonalStripVisits,DiagonalStripPeriodicity}.lean "$build/"
cp "$speed/"{PassageSpacing,PassagePacking,PassageSpeedTrigger,PassageUpperSpeed}.lean "$build/"
cp "$windows/PassageBursts.lean" "$slabs/PassageSlabs.lean" "$build/"
cp "$rate/"{PassageCatalogue,PassageOccupation,PassageSlack,PassageRate}.lean "$build/"
cp "$hull/"{TraceHull,PassageClosedKeys}.lean "$passage/FinitePassage.lean" "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in EastExcursionReplay EastExcursionTrace DiagonalCutPumping DiagonalStripVisits DiagonalStripPeriodicity FinitePassage PassageSpacing PassagePacking PassageSpeedTrigger PassageUpperSpeed TraceHull PassageClosedKeys PassageCatalogue PassageOccupation PassageSlack PassageRate PassageBursts PassageSlabs PassageLedger PassageSlabRate AuditLocal; do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done

