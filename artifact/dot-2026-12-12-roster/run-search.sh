#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
base="$repo/artifact/dot-2026-12-12-width-ten"
paired="$repo/artifact/dot-2026-12-12-paired-replay"
out=""
if [[ $# -gt 0 ]]; then out=$(realpath -m "$1"); fi
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cp "$repo/LangtonsAnt.lean" "$base/"{TenMask,TenFrontier,TenClosure}.lean "$paired/TenPair.lean" "$here/"{TenBits,TenBuckets,TenRoster,TenRosterSearch}.lean "$build/"
cd "$build"
export LEAN_NUM_THREADS=1 LEAN_PATH="$build"
for f in LangtonsAnt TenMask TenFrontier TenClosure TenPair TenBits TenBuckets TenRoster TenRosterSearch; do
  lean -j1 -M1536 -DwarningAsError=true -c "$f.c" -o "$f.olean" "$f.lean"
  leanc -O3 -c "$f.c" -o "$f.o"
done
leanc -O3 ./*.o -o run
if [[ -z "$out" ]]; then ./run; else ./run "$out"; fi
