#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
strip="$repo/artifact/dot-2026-12-12-strip"
axis=${FAST_AXIS:-"$repo/artifact/dot-2026-12-12-fast-axis"}
ten="$repo/artifact/dot-2026-12-12-width-ten"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
if [[ $# == 0 ]]; then
  (cd "$repo"; lake build +SingleFlipReduction +BlankHighway +Symmetry)
  deps="$repo/.lake/build/lib/lean"
elif [[ $# == 1 ]]; then
  deps="$1"
else
  echo 'Usage: bash check.sh [prebuilt-release-LEAN_PATH]' >&2
  exit 2
fi
build=$(mktemp -d); trap 'rm -rf -- "$build"' EXIT
cp "$here/"*.lean "$build/"
cp "$strip/"{EastExcursionReplay,EastExcursionTrace,DiagonalCutPumping}.lean "$build/"
cp "$axis/"{FreshMachine,FreshCatalog,FreshStash,FreshFlight,FreshFees}.lean "$build/"
cp "$ten/"{TenMask,TenSeed}.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$deps"
python3 "$here/make_octet.py"
python3 - "$here/generated.sha256" <<'PY'
import hashlib
from pathlib import Path
import sys
for line in Path(sys.argv[1]).read_text().splitlines():
    want, name = line.split()
    if hashlib.sha256(Path(name).read_bytes()).hexdigest() != want:
        raise SystemExit(f"Unexpected regenerated source: {name}")
PY
for f in EastExcursionReplay EastExcursionTrace DiagonalCutPumping FreshMachine FreshCatalog FreshStash FreshFlight FreshFees TenMask TenSeed OctetPool OctetMachine OctetChecks{0..30} OctetCertificate OctetStore OctetContacts OctetSeed OctetSolid OctetFlight OctetCapture; do
  lean -j1 -M2200 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee actual.log
  if grep -Eq 'sorryAx|ofReduceBool' actual.log; then exit 1; fi
  if [[ "$f" == Octet* && "$f" != OctetMachine && "$f" != OctetPool && "$f" != OctetChecks* ]]; then diff -u "$here/axioms-$f.txt" actual.log; fi
done
