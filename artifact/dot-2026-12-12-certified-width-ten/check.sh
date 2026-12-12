#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
base="$repo/artifact/dot-2026-12-12"
dict="$base-dictionary"
roster="$base-roster"
speed="$base-speed"
passage="$base-passage"
reduction="$base-width-reduction"
odd="$base-odd-strip"
rect="$base-finite-rectangles"
if [[ $# != 1 ]]; then
  printf 'Usage: %s ABSOLUTE_WORK_DIRECTORY\n' "$0" >&2
  exit 2
fi
mkdir -p "$1"
work=$(cd "$1" && pwd)
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
if [[ ! -f "$work/rows.tsv" ]]; then
  bash "$roster/run-search.sh" "$work/rows.tsv"
fi
printf 'c14908c377b72432d1fd6cb65e854fa5070186ad2d9f62c353ac2bdbc67e7415  rows.tsv\n' |
  (cd "$work"; sha256sum -c)
if [[ ! -f "$work/generated/RosterDictFinal.lean" ]]; then
  python3 "$dict/make_roster_dict.py" "$work/rows.tsv" "$work/generated"
fi
bash "$dict/build-deps.sh" "$work/deps"
(cd "$repo"; lake build +BallisticGeneral)
cp "$passage/FinitePassage.lean" "$speed/"*.lean "$reduction/WidthTenConjecture.lean" \
  "$odd/TenOdd.lean" "$rect/"{TenCrossing,TenRectangle,TenWindow}.lean "$here/TenDetect.lean" "$work/deps/"
(
  cd "$work/deps"
  export LEAN_PATH="$work/deps:$repo/.lake/build/lib/lean"
  for f in FinitePassage PassageSpacing PassagePacking PassageSpeedTrigger PassageUpperSpeed WidthTenConjecture TenOdd TenCrossing TenRectangle TenWindow TenDetect; do
    lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
    if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
  done
)
(
  cd "$work/generated"
  LEAN_PATH="$work/deps:$repo/.lake/build/lib/lean" python3 "$dict/build_roster_dict.py" --jobs 3
)
cp "$here/CertifiedWidthTen.lean" "$work/deps/"
(
  cd "$work/deps"
  export LEAN_PATH="$work/deps:$work/generated:$repo/.lake/build/lib/lean"
  lean -j1 -M1536 -DwarningAsError=true -o CertifiedWidthTen.olean CertifiedWidthTen.lean | tee CertifiedWidthTen.log
  ! grep -Eq 'sorryAx|ofReduceBool' CertifiedWidthTen.log
  diff -u "$here/axioms-CertifiedWidthTen.txt" CertifiedWidthTen.log
)
