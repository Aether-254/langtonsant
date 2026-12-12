#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then
  echo 'Provide the compiled ranked, ElevenCertified, MidPeriodCases and Period126Verified LEAN_PATH.' >&2
  exit 2
fi
lean --version | grep -F 'version 4.36.0,'
out=$(mktemp -d); trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$1"
cp "$here/"*.lean "$out/"
cd "$out"
for m in DelayRank DelayTable DelayFrontier DelayClock DelayPort DelayWindow DelayCharge DelayCross DelayPadding DelayView DelayGuard DelayScan DelayProof DelayBridge DelayEleven DelaySouthTop DelaySouthBottom DelayNorthTop DelayNorthBottom DelayWidth Delay134 AuditDelay NextBand ObliqueNext Oblique134Verified; do
  lean -j1 -M2000 -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$m.log" || exit 1
  if [[ -f "$here/axioms-$m.txt" ]]; then diff -u "$here/axioms-$m.txt" "$m.log"; fi
done
(cd "$here"; python3 regenerate_delay.py --direct)
