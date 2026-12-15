#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then
  echo 'Supply precompiled GapAffine, PhaseMass, RootSearch and their dependencies in an absolute colon-separated LEAN_PATH.' >&2
  exit 2
fi
lean --version | grep -F 'version 4.36.0,'
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$1"
cp "$here/"*.lean "$out/"
cd "$out"
for f in AdaptiveHit AdaptivePoint AdaptiveEdge AdaptiveSum AdaptiveCap AdaptiveCut AdaptiveGain AdaptivePick AdaptiveExplore AdaptiveNormalize AdaptiveCheck; do
  lean -j1 -M1450 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log" || exit 1
done
lean -j1 -M1450 -DwarningAsError=true AuditAdaptive.lean | tee audit.log
! grep -Eq 'sorryAx|ofReduceBool' audit.log || exit 1
diff -u "$here/axioms.txt" audit.log
