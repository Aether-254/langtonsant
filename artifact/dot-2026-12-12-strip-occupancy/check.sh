#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then echo 'Provide the precompiled StripPair and TimeReversal LEAN_PATH.' >&2; exit 2; fi
build=$(mktemp -d); trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build:$1"
lean --version | grep -F 'version 4.36.0,'
for f in StripMark StripRow StripOccupancy; do
  lean -j1 -M1500 -DwarningAsError=true -o "$build/$f.olean" "$here/$f.lean"
done
for f in AuditStripOccupancy StripRadius; do
  lean -j1 -M1500 -DwarningAsError=true "$here/$f.lean" | tee "$build/$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$build/$f.log" || exit 1
  diff -u "$here/axioms-$f.txt" "$build/$f.log"
done
