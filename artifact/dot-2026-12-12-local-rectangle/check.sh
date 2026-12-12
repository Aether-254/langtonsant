#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
base="$repo/artifact/dot-2026-12-12"
export LEAN_NUM_THREADS=1
build=$(mktemp -d); trap 'rm -rf -- "$build"' EXIT
bash "$base-dictionary/build-deps.sh" "$build"
cp "$base-ports/"{Corner,TightRecordPorts}.lean "$base-nested-ports/"{Nesting,NestedTable7,NestedTable8,NestedTable9,NestedTables,TightFreshFront}.lean "$build/"
cp "$base-window-delay/"{WindowDelay,WindowDelay8,WindowDelay9,WindowDelay10,WindowSpeed}.lean "$base-finite-rectangles/"{TenCrossing,TenRectangle}.lean "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in Corner TightRecordPorts Nesting NestedTable7 NestedTable8 NestedTable9 NestedTables TightFreshFront WindowDelay WindowDelay8 WindowDelay9 WindowDelay10 WindowSpeed TenCrossing TenRectangle LocalFront LocalDelay LocalRectangle LocalPattern; do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
  if [[ -f "$here/axioms-$f.txt" ]]; then diff -u "$here/axioms-$f.txt" "$f.log"; fi
done
