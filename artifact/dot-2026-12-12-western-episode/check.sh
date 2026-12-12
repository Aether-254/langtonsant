#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then
  echo 'Provide the colon-separated LEAN_PATH of the precompiled dependencies.' >&2
  exit 2
fi
build=$(mktemp -d); trap 'rm -rf -- "$build"' EXIT
cp "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$1" LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
for f in WesternEpisodeData WesternEpisode WesternGate FreshFloorTurn CutResidue; do
  lean -j1 -M1460 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee actual.log
  ! grep -Eq 'sorryAx|ofReduceBool' actual.log
  diff -u "$here/axioms-$f.txt" actual.log
done
