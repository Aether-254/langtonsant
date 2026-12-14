#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
base="$repo/artifact/dot-2026-12-12"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
(cd "$here";sha256sum -c SHA256SUMS.txt)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
compile(){
  lean -j1 -M1536 -DwarningAsError=true -o "$1.olean" "$1.lean" | tee "$1.log"
  if grep -Eq 'sorryAx|ofReduce(Bool|Nat)' "$1.log"; then exit 1; fi
}
if [[ $# == 1 ]]; then
  export LEAN_PATH="$build:$1"
  cd "$build"
elif [[ $# == 0 ]]; then
  (cd "$repo"; lake build +PeriodicWordRealization)
  cp "$base-strip/"{EastExcursionReplay,EastExcursionTrace,DiagonalCutPumping,DiagonalStripVisits,DiagonalStripPeriodicity}.lean "$build/"
  cp "$base-effective/"{DiagonalCutDriftBound,DiagonalColumnPeriodBound,DiagonalTwoWallVisits,DiagonalStripEffectiveDrift,DiagonalStripFiniteCandidates}.lean "$build/"
  cp "$base-oblique/"Oblique{Rank,Visits,Columns,Edges,Alphabet,Padding,Pump,Tail,Tube}.lean "$build/"
  export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
  cd "$build"
  for f in EastExcursionReplay EastExcursionTrace DiagonalCutPumping DiagonalStripVisits \
      DiagonalStripPeriodicity DiagonalCutDriftBound DiagonalColumnPeriodBound \
      DiagonalTwoWallVisits DiagonalStripEffectiveDrift DiagonalStripFiniteCandidates \
      ObliqueRank ObliqueVisits ObliqueColumns ObliqueEdges ObliqueAlphabet ObliquePadding \
      ObliquePump ObliqueTail ObliqueTube; do
    compile "$f"
  done
else
  echo 'Usage: bash check.sh [PRIOR_LEAN_PATH]' >&2
  exit 2
fi
cp "$here/"Meridian*.lean "$build/"
for f in MeridianCap MeridianLoop MeridianDouble MeridianWord MeridianAudit;do
  compile "$f"
done
diff -u "$here/axioms.txt" MeridianAudit.log
