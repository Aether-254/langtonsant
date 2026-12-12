#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
flux="$repo/artifact/dot-2026-12-12-front-flux"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d); trap 'rm -rf -- "$build"' EXIT
cp "$repo/LangtonsAnt.lean" "$flux/FrontFlux.lean" "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build"
for f in LangtonsAnt FrontFlux FrontGradient FrontRetrace FrontDetours; do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean"
done
for f in FrontGradient FrontDetours; do
  lean -j1 -M1536 -DwarningAsError=true "Audit$f.lean" | tee actual.log
  ! grep -Eq 'sorryAx|ofReduceBool' actual.log
  diff -u "$here/axioms-$f.txt" actual.log
done
