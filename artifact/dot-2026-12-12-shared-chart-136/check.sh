#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
[[ $# = 2 ]] || { echo 'Usage: bash check.sh PRIOR_PATH OUTPUT'; exit 2; }
mkdir -p "$2"; out=$(cd "$2" && pwd)
(cd "$here"; sha256sum -c --strict SHA256SUMS.txt)
cp "$here/"*.lean "$out/"
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
cd "$out"
lean --version | grep -F 'version 4.36.0,'
while read -r f; do
  lean -j1 -M2200 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if [[ -f "$here/axioms-$f.txt" ]]; then cmp "$here/axioms-$f.txt" "$f.log"; else test ! -s "$f.log"; fi
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log" || exit 1
done < "$here/order.txt"
