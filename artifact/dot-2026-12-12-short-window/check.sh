#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
base="$repo/artifact/dot-2026-12-12"
if [[ $# != 1 ]]; then echo 'Provide a certified width-ten work directory.' >&2; exit 2; fi
work=$(cd "$1" && pwd)
export LEAN_NUM_THREADS=1
bash "$base-footprint/check.sh" "$work" --full
mkdir -p "$work/short-window-deps"
cp "$here/"*.lean "$work/short-window-deps/"
cd "$work/short-window-deps"
export LEAN_PATH="$work/short-window-deps:$work/footprint-deps:$work/deps:$work/generated:$work/cap-proof:$repo/.lake/build/lib/lean"
for f in FootprintDetector ShortWindowCertified; do
  lean -j1 -M1450 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
  diff -u "$here/axioms-$f.txt" "$f.log"
done
