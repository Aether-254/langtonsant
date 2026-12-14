#!/usr/bin/env bash
set -euo pipefail
[[ $# = 1 ]] || { echo 'Provide dependency LEAN_PATH including the checked Trio build.' >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
cp "$here/"{DuetFrame,TrioFrame}.lean "$out/"
cd "$out"
for m in DuetFrame TrioFrame; do
  lean -j1 -M1500 -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$m.log" || exit 1
  diff -u "$here/axioms-$m.txt" "$m.log"
done
