#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
strip="$repo/artifact/dot-2026-12-12-strip"
axis="$repo/artifact/dot-2026-12-12-fast-axis"
seven="$repo/artifact/dot-2026-12-12-axis-thirty"
ten="$repo/artifact/dot-2026-12-12-width-ten"
capture="$repo/artifact/dot-2026-12-12-axis-capture"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
if [[ $# == 0 ]]; then
  (cd "$repo"; lake build +SingleFlipReduction +BlankHighway +Symmetry +PackedFinite)
  deps="$repo/.lake/build/lib/lean"
elif [[ $# == 1 ]]; then
  deps="$1"
else
  echo 'Usage: bash check.sh [prebuilt-release-LEAN_PATH]' >&2
  exit 2
fi
build=$(mktemp -d); trap 'rm -rf -- "$build"' EXIT
cp "$here/"*.lean "$build/"
cp "$capture/"{AxisCaptureMachine,AxisCaptureBank,AxisCaptureSeed,AxisCaptureFlight,AxisCapture}.lean "$build/"
cp "$strip/"{EastExcursionReplay,EastExcursionTrace,DiagonalCutPumping}.lean "$build/"
cp "$axis/"{FreshMachine,FreshCatalog,FreshStash,FreshFlight,FreshFees}.lean "$build/"
cp "$seven/"{SevenMachine,SevenCertificate,SevenContacts,SevenBridge,SevenFlight}.lean "$build/"
cp "$ten/"{TenMask,TenSeed}.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$deps"
for f in EastExcursionReplay EastExcursionTrace DiagonalCutPumping FreshMachine FreshCatalog FreshStash FreshFlight FreshFees \
    SevenMachine SevenCertificate SevenContacts SevenBridge SevenFlight TenMask TenSeed \
    AxisCaptureMachine AxisCaptureBank AxisCaptureSeed AxisCaptureFlight AxisCapture AxisCaptureSharp; do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee actual.log
  if grep -Eq 'sorryAx|ofReduceBool' actual.log; then exit 1; fi
  if [[ "$f" == AxisCaptureSharp ]]; then diff -u "$here/axioms-$f.txt" actual.log; fi
done
