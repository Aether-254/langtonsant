#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then echo 'Provide the compiled MomentEscape, AsymptoticVelocity and BoardTraceInduced LEAN_PATH.' >&2; exit 2; fi
lean --version | grep -F 'version 4.36.0,'
out=$(mktemp -d); trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$1"
cp "$here/CentroidVelocity.lean" "$out/"
cd "$out"
lean -j1 -M1650 -DwarningAsError=true -o CentroidVelocity.olean CentroidVelocity.lean | tee axioms.log
! grep -Eq 'sorryAx|ofReduceBool' axioms.log || exit 1
diff -u "$here/axioms.txt" axioms.log
