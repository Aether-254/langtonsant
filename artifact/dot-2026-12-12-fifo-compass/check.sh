#!/usr/bin/env bash
set -euo pipefail
[[ $# = 1 ]] || { echo 'Provide absolute precompiled dependency LEAN_PATH.' >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
(cd "$here"; sha256sum -c SHA256SUMS.txt)
lean --version | grep -F 'version 4.36.0,'
cp "$here/"*.lean "$out/"
cd "$out"
for f in FoldCompass FoldRoster FoldExample; do
  lean -j1 -M1500 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log" || exit 1
  diff -u "$here/axioms-$f.txt" "$f.log"
done
