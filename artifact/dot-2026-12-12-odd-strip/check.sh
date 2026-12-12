#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
dict="$repo/artifact/dot-2026-12-12-dictionary"
export LEAN_NUM_THREADS=1
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
bash "$dict/build-deps.sh" "$build"
cp "$here/TenOdd.lean" "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
lean -j1 -M1536 -DwarningAsError=true -o TenOdd.olean TenOdd.lean | tee out.log
! grep -Eq 'sorryAx|ofReduceBool' out.log
diff -u "$here/axioms-TenOdd.txt" out.log
