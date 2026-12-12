#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
if [[ $# != 1 ]]; then
  echo 'Provide precompiled CertifiedWidthTwelve and Axial104 LEAN_PATH.' >&2
  exit 2
fi
out=$(mktemp -d); trap 'rm -rf -- "$out"' EXIT
(cd "$repo"; lake build +TwoCellDiagonalRank)
export LEAN_PATH="$out:$1:$repo/.lake/build/lib/lean" LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
cp "$here/"*.lean "$out/"
cd "$out"
for f in RankedClocks RankedTransfer RankedStrip RankedMass RankedPacked RankedSlots RankedTable RankedProject   RankedShape RankedExplore RankedPartition RankedCoverage RankedAtlas RankedCheapTop RankedCheapBottom   RankedDeepTop RankedDeepBottom RankedSpan; do
  lean -j1 -M1530 -DwarningAsError=true -o "$f.olean" "$f.lean"
done
lean -j1 -M1530 -DwarningAsError=true AuditRanked.lean | tee ranked.log
! grep -Eq 'sorryAx|ofReduceBool' ranked.log
diff -u "$here/axioms.txt" ranked.log
python3 "$here/regenerate_ranked.py" --direct
lean -j1 -M1800 -DwarningAsError=true -o Period104Bridge.olean Period104Bridge.lean
lean -j1 -M1800 -DwarningAsError=true -o Period104Verified.olean Period104Verified.lean | tee public.log
! grep -Eq 'sorryAx|ofReduceBool' public.log
diff -u "$here/axioms-Period104Verified.txt" public.log
