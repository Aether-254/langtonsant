#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
strip="$repo/artifact/dot-2026-12-12-strip"
axis=${FAST_AXIS:-"$repo/artifact/dot-2026-12-12-fast-axis"}
wide="$repo/artifact/dot-2026-12-12-axis-thirty-four"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
if [[ $# == 0 ]]; then
  (cd "$repo"; lake build +PeriodicWordRealization +Symmetry +UnitDiagonal +BoundedMemory)
  deps="$repo/.lake/build/lib/lean"
elif [[ $# == 1 || $# == 2 ]]; then
  deps="$1"
else
  echo 'Usage: bash check.sh [prebuilt-release-LEAN_PATH [writable-build-directory]]' >&2
  exit 2
fi
if [[ $# == 2 ]]; then mkdir -p "$2"; build=$(cd "$2" && pwd)
else build=$(mktemp -d); trap 'rm -rf -- "$build"' EXIT; fi
cp "$here/"*.lean "$build/"
cp "$strip/"{EastExcursionReplay,EastExcursionTrace,DiagonalCutPumping,DiagonalStripVisits,DiagonalStripPeriodicity}.lean "$build/"
cp "$axis/"{FreshMachine,FreshCatalog,FreshStash,FreshFlight,FreshFees}.lean "$build/"
cp "$wide/"{EightMachine,EightStore}.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$deps"
python3 "$here/make_nine.py"
python3 - "$here/generated.sha256" <<'PY'
import hashlib
from pathlib import Path
import sys
for line in Path(sys.argv[1]).read_text().splitlines():
    want, name = line.split()
    if hashlib.sha256(Path(name).read_bytes()).hexdigest() != want:
        raise SystemExit(f"Unexpected regenerated source: {name}")
PY
for f in EastExcursionReplay EastExcursionTrace DiagonalCutPumping DiagonalStripVisits DiagonalStripPeriodicity FreshMachine FreshCatalog FreshStash FreshFlight FreshFees EightMachine EightStore NinePool NineMachine NineChecks{0..16} NineCertificate NineStore NineContacts NineSolid NineFlight NineTransfer NineSpeed NinePeriod; do
  lean -j1 -M2200 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee actual.log
  if grep -Eq 'sorryAx|ofReduceBool' actual.log; then exit 1; fi
  if [[ "$f" == Nine* && "$f" != NineMachine && "$f" != NinePool && "$f" != NineChecks* ]]; then diff -u "$here/axioms-$f.txt" actual.log; fi
done
