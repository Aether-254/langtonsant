#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
base="$repo/artifact/dot-2026-12-12-axial"
build=$(mktemp -d); trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +TwoCellAxial +Symmetry)
cp "$base/"{AxialWindow,AxialEightMasks,AxialEight}.lean "$here/TwoAxialFrame.lean" "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean" LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
for f in AxialWindow AxialEightMasks AxialEight TwoAxialFrame; do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log"
done
diff -u "$here/axioms.txt" TwoAxialFrame.log
