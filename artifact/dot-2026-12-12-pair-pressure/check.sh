#!/usr/bin/env bash
set -euo pipefail
[[ $# = 1 ]] || { echo 'Provide absolute module search path including DiagonalPassage.' >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
cp "$here/"*.lean "$out/"
cd "$out"
for f in DiagonalOrigins DiagonalLower DiagonalUpper DiagonalRecord DiagonalPressure DiagonalCorner AuditDiagonalCorner; do
  lean -j1 -M1260 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log" || exit 1
done
if [[ -e "$here/axioms.txt" ]]; then diff -u "$here/axioms.txt" AuditDiagonalCorner.log; fi
