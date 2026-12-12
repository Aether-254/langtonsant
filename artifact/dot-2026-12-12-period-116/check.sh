#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then echo 'Provide the compiled short-diagonal and period-classified LEAN_PATH.' >&2; exit 2; fi
lean --version | grep -F 'version 4.36.0,'
out=$(mktemp -d); trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$1"
cp "$here/"*.lean "$here/regenerate_band.py" "$out/"
cd "$out"
for m in RankedHorizon PaddedClock PaddedTransfer PaddedStrip PaddedMass PaddedBounds PaddedSpan RankedBand BandBudgets BandCoverage RankedBandCheapTop RankedBandCheapBottom RankedBandDeepTop RankedBandDeepBottom BandSpan; do
  lean -j1 -M1650 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
lean -j1 -M1650 -DwarningAsError=true AuditBand.lean | tee axioms-band.log
diff -u "$here/axioms-band.txt" axioms-band.log
for m in Period116Bridge Period116Verified; do
  lean -j1 -M2650 -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "axioms-$m.log"
  diff -u "$here/axioms-$m.txt" "axioms-$m.log"
done
! grep -Eq 'sorryAx|ofReduceBool' axioms-*.log || exit 1
python3 regenerate_band.py --direct
