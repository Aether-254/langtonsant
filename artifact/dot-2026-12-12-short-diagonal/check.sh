#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 && $# != 2 ]]; then echo 'Provide precompiled RankedPartition LEAN_PATH and optionally a writable output directory.' >&2; exit 2; fi
if [[ $# == 2 ]]; then mkdir -p "$2"; out=$(cd "$2" && pwd)
else out=$(mktemp -d); trap 'rm -rf -- "$out"' EXIT; fi
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
cp "$here/"*.lean "$out/"
cd "$out"
for f in RankedSeven PaddedClock PaddedTransfer PaddedStrip PaddedMass PaddedBounds RankedSevenTop RankedSevenBottom PaddedSpan; do
  lean -j1 -M1530 -DwarningAsError=true -o "$f.olean" "$f.lean"
done
lean -j1 -M1530 -DwarningAsError=true AuditPadded.lean | tee audit.log
! grep -Eq 'sorryAx|ofReduceBool' audit.log
diff -u "$here/axioms.txt" audit.log
python3 "$here/regenerate_seven.py" --direct
