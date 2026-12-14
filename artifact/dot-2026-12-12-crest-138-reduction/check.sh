#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
[[ $# = 2 || $# = 3 ]] || { echo 'Usage: bash check.sh PRIOR_PATH OUTPUT [--preflight]'; exit 2; }
[[ -z ${3:-} || ${3:-} = --preflight ]] || exit 2
mkdir -p "$2"; out=$(cd "$2" && pwd)
(cd "$here"; sha256sum -c SHA256SUMS.txt)
cp "$here/"*.lean "$out/"
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
cd "$out"
lean --version | grep -F 'version 4.36.0,'
for f in Crest138Limits Crest138Search Crest138Work Crest138Whole Crest138Transport Crest138Strip Crest138Projection Crest138Comparison Crest138Partner Crest138Near Crest138FullWork Crest138Reduction CrestWideReuse; do
  lean -j1 -M1850 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if [[ -f "$here/axioms-$f.txt" ]]; then cmp "$here/axioms-$f.txt" "$f.log"; else test ! -s "$f.log"; fi
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log"
done
if [[ ${3:-} = --preflight ]]; then
  lean -j1 -M1850 -DwarningAsError=true --run Crest138Dump.lean > crest138-trace.txt
  lean -j1 -M1850 -DwarningAsError=true --run Crest138FullDump.lean > crest138-full-trace.txt
  python3 "$here/make_width16.py" --small 2000 --large 26500
  python3 "$here/make_width14.py" --small 2200 --large 33000
  echo 'Generic proofs checked; numerical preflight only, generated numeric proofs not yet checked.'
fi
