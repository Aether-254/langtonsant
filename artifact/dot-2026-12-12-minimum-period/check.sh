#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then echo 'Provide the precompiled dependency LEAN_PATH.' >&2; exit 2; fi
out=$(mktemp -d); trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
cp "$here/"*.lean "$out/"
cd "$out"
lean -j1 -M1800 -DwarningAsError=true -o ShortPeriodGlobal.olean ShortPeriodGlobal.lean | tee bridge.log
! grep -Eq 'sorryAx|ofReduceBool' bridge.log
lean -j1 -M1800 -DwarningAsError=true -o Minimum104Verified.olean Minimum104Verified.lean | tee public.log
! grep -Eq 'sorryAx|ofReduceBool' public.log
diff -u "$here/axioms-Minimum104Verified.txt" public.log
