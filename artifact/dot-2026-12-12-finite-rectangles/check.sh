#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
dict="$repo/artifact/dot-2026-12-12-dictionary"
export LEAN_NUM_THREADS=1
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
bash "$dict/build-deps.sh" "$build"
cp "$here/"*.lean "$repo/artifact/dot-2026-12-12-width-reduction/WidthTenConjecture.lean" "$build/"
# WidthTenConjecture also needs the passage speed lemmas.
cp "$repo/artifact/dot-2026-12-12-passage/FinitePassage.lean" "$repo/artifact/dot-2026-12-12-speed/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
(cd "$repo"; lake build +BallisticGeneral)
for f in FinitePassage PassageSpacing PassagePacking PassageSpeedTrigger PassageUpperSpeed WidthTenConjecture TenCrossing TenRectangle ShiftedTenSeed TenWindow; do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
  if [[ -f "$here/axioms-$f.txt" ]]; then diff -u "$here/axioms-$f.txt" "$f.log"; fi
done
