#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then echo 'Provide the compiled ShortDrifts, AxisTenSpeed and AxialMinimum148 LEAN_PATH.' >&2; exit 2; fi
lean --version | grep -F 'version 4.36.0,'
out=$(mktemp -d); trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$1"
cp "$here/ObliqueNormalize.lean" "$out/"
cd "$out"
lean -j1 -M2650 -DwarningAsError=true -o ObliqueNormalize.olean ObliqueNormalize.lean | tee axioms.log
! grep -Eq 'sorryAx|ofReduceBool' axioms.log || exit 1
diff -u "$here/axioms.txt" axioms.log
