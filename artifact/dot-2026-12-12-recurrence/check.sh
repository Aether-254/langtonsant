#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cp "$repo/LangtonsAnt.lean" "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build"
lean -j1 -M1536 -DwarningAsError=true -o LangtonsAnt.olean LangtonsAnt.lean
lean -j1 -M1536 -DwarningAsError=true -o RecurrentBarriers.olean RecurrentBarriers.lean
lean -j1 -M1536 -DwarningAsError=true AuditRecurrentBarriers.lean | tee axioms.actual
! grep -Eq 'sorryAx|ofReduceBool' axioms.actual
diff -u "$here/axioms-RecurrentBarriers.txt" axioms.actual
