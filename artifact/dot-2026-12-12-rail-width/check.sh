#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then echo 'Provide the precompiled dependencies in LEAN_PATH.' >&2; exit 2; fi
build=$(mktemp -d); trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build:$1"
lean --version | grep -F 'version 4.36.0,'
for f in AxialRailDensity AxialRailWidth; do
  lean -j1 -M1450 -DwarningAsError=true -o "$build/$f.olean" "$here/$f.lean"
done
for f in AuditAxialRailDensity AuditAxialRailWidth AxialWidthAt140; do
  lean -j1 -M1450 -DwarningAsError=true "$here/$f.lean" | tee "$build/out"
  ! grep -Eq 'sorryAx|ofReduceBool' "$build/out" || exit 1
  diff -u "$here/axioms-$f.txt" "$build/out"
done
