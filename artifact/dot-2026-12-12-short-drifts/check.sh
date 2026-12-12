#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then echo 'Provide precompiled dependency LEAN_PATH.' >&2; exit 2; fi
build=$(mktemp -d); trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build:$1" LEAN_NUM_THREADS=1
cp "$here/"*.lean "$build/"
cd "$build"
lean --version | grep -F 'version 4.36.0,'
for f in ShortDrifts ThreeColumnEquality; do
  lean -j1 -M1450 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee actual.log
  ! grep -Eq 'sorryAx|ofReduceBool' actual.log
  diff -u "$here/axioms-$f.txt" actual.log
done
