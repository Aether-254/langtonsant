#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
[[ $# = 1 ]] || { echo 'Provide the precompiled dependency LEAN_PATH.' >&2; exit 2; }
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
cp "$here/"*.lean "$out/"
cd "$out"
for m in OddTransit WideOddTransit AuditOddTransit; do
  lean -j1 -M1700 -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$m.log" || exit 1
done
if [[ -f "$here/axioms.txt" ]]; then diff -u "$here/axioms.txt" AuditOddTransit.log; fi
