#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then echo 'Provide the compiled WindowOnline LEAN_PATH.' >&2; exit 2; fi
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d); trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build:$1"
lean -j1 -M1600 -DwarningAsError=true -o "$build/WindowHash.olean" "$here/WindowHash.lean" | tee "$build/audit"
! grep -Eq 'sorryAx|ofReduceBool' "$build/audit" || exit 1
diff -u "$here/axioms.txt" "$build/audit"
lean --run "$here/Smoke.lean"
