#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then
  echo 'Provide the compiled ranked, Period116Bridge Clock42Verified, and ShortRoster LEAN_PATH.' >&2
  exit 2
fi
lean --version | grep -F 'version 4.36.0,'
out=$(mktemp -d); trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$1"
cp "$here/"*.lean "$out/"
cd "$out"
for m in BulkCore BulkCorrect RankedPeek RankedRelabel RankedReserve RankedSight SightBudgets SightCoverage RankedSightCheapTop RankedSightCheapBottom RankedSightDeepTop RankedSightDeepBottom SightSpan AuditSight Period124Bridge Period124Verified Period126Verified ShortRoster126; do
  lean -j1 -M2200 -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$m.log" || exit 1
  if [[ -f "$here/axioms-$m.txt" ]]; then diff -u "$here/axioms-$m.txt" "$m.log"; fi
done
(cd "$here"; python3 regenerate_sight.py --direct)
