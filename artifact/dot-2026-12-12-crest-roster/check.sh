#!/usr/bin/env bash
set -euo pipefail
[[ $# = 1 ]] || { echo 'Provide the precompiled dependency LEAN_PATH.' >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
(cd "$here"; sha256sum --check SHA256SUMS.txt)
lean --version | grep -F 'version 4.36.0,'
cp "$here/CrestRoster.lean" "$out/"
cd "$out"
lean -j1 -M1500 -DwarningAsError=true -o CrestRoster.olean CrestRoster.lean | tee audit.log
! grep -Eq 'sorryAx|ofReduceBool' audit.log || exit 1
diff -u "$here/axioms.txt" audit.log
