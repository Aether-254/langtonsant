#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cp "$repo/LangtonsAnt.lean" "$here/"{TenMask,TenFrontier,TenClosure,TenSearch}.lean "$build/"
cd "$build"
export LEAN_NUM_THREADS=1 LEAN_PATH="$build"
for f in LangtonsAnt TenMask TenFrontier TenClosure TenSearch; do
  lean -j1 -M1536 -DwarningAsError=true -c "$f.c" -o "$f.olean" "$f.lean"
  leanc -O3 -c "$f.c" -o "$f.o"
done
leanc -O3 ./*.o -o run
./run
