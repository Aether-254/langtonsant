#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
[[ $# = 2 || $# = 3 ]] || { echo 'Usage: bash check.sh PRIOR_PATH OUTPUT [--preflight]'; exit 2; }
[[ -z ${3:-} || ${3:-} = --preflight ]] || exit 2
mkdir -p "$2"; out=$(cd "$2" && pwd)
(cd "$here"; sha256sum -c --strict SHA256SUMS.txt)
cp "$here/"*.lean "$out/"
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
cd "$out"
lean --version | grep -F 'version 4.36.0,'
for f in CrestShapeTerminal CrestUntimedRow CrestUntimedPartner CrestNine Crest142Terminal Crest142Work Crest146Whole Crest146Transport Crest146Strip Crest146Projection Crest146Comparison Crest146Partner Crest146Near Crest146Work CrestLaterReduction; do
  lean -j1 -M2200 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if [[ -f "$here/axioms-$f.txt" ]]; then cmp "$here/axioms-$f.txt" "$f.log"; else test ! -s "$f.log"; fi
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log" || exit 1
done
if [[ ${3:-} = --preflight ]]; then
  lean -j1 -M2200 -DwarningAsError=true --run Crest142Dump.lean > crest142-untimed-trace.txt
  lean -j1 -M2200 -DwarningAsError=true --run Crest146Dump.lean > crest146-trace.txt
  ! grep -Eq '^FAIL |error:' crest142-untimed-trace.txt || exit 1
  sha256sum -c --strict "$here/preflights.sha256"
  python3 "$here/make_width142.py" --small 6500 --large 25000
  python3 "$here/make_width146.py" --small 6500 --large 42000
  echo 'Interpreted preflight only; the generated numerical partitions have not been checked.'
fi
