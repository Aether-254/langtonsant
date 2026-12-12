#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
strip="$repo/artifact/dot-2026-12-12-strip"
axis=${FAST_AXIS:-"$repo/artifact/dot-2026-12-12-fast-axis"}
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
if [[ $# == 0 ]]; then
  (cd "$repo"; lake build +PeriodicWordRealization +Symmetry +UnitDiagonal +BoundedMemory)
  deps="$repo/.lake/build/lib/lean"
elif [[ $# == 1 ]]; then
  deps="$1"
else
  echo 'Usage: bash check.sh [prebuilt-release-LEAN_PATH]' >&2
  exit 2
fi
build=$(mktemp -d); trap 'rm -rf -- "$build"' EXIT
cp "$here/"*.lean "$build/"
cp "$strip/"{EastExcursionReplay,EastExcursionTrace,DiagonalCutPumping,DiagonalStripVisits,DiagonalStripPeriodicity}.lean "$build/"
cp "$axis/"{FreshMachine,FreshCatalog,FreshStash,FreshFlight,FreshFees}.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$deps"
python3 "$here/make_eight.py" > predicted
sed -n '/^def library : Pool$/,/^  | _ => \[\]$/p' EightMachine.lean > supplied
diff -u supplied predicted
python3 "$here/make_eight.py" checks
for f in EastExcursionReplay EastExcursionTrace DiagonalCutPumping DiagonalStripVisits DiagonalStripPeriodicity FreshMachine FreshCatalog FreshStash FreshFlight FreshFees EightMachine EightChecks{0..7} EightCertificate EightStore EightContacts EightSolid EightFlight EightTransfer EightSpeed EightPeriod; do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee actual.log
  if grep -Eq 'sorryAx|ofReduceBool' actual.log; then exit 1; fi
  if [[ "$f" == Eight* && "$f" != EightMachine && "$f" != EightChecks* ]]; then diff -u "$here/axioms-$f.txt" actual.log; fi
done
