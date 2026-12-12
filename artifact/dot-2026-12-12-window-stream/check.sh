#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then echo 'Provide the compiled WideWindow and EnergyWindowVerified LEAN_PATH.' >&2; exit 2; fi
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d); trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build:$1"
lean -j1 -M1600 -DwarningAsError=true -o "$build/WindowOnline.olean" "$here/WindowOnline.lean" | tee "$build/online"
lean -j1 -M1600 -DwarningAsError=true -o "$build/WindowOnlineVerified.olean" "$here/WindowOnlineVerified.lean" | tee "$build/verified"
! grep -Eq 'sorryAx|ofReduceBool' "$build/online" "$build/verified" || exit 1
diff -u "$here/axioms-online.txt" "$build/online"
diff -u "$here/axioms-verified.txt" "$build/verified"
