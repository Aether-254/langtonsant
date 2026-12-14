#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
[[ $# = 2 ]] || { echo 'Usage: bash check.sh PRIOR_PATH BUILD_DIR'; exit 2; }
mkdir -p "$2"; out=$(cd "$2" && pwd)
(cd "$here"; sha256sum -c SHA256SUMS.txt)
cp "$here/"*.lean "$out/"
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
cd "$out"; mkdir -p verified
lean --version | grep -F 'version 4.36.0,'
epoch=$(sha256sum "$here/SHA256SUMS.txt" | cut -d' ' -f1)
check() {
  local f="$1" mark="verified/$1"
  if [[ -s "$f.olean" && -s "$mark" ]] && [[ $(head -n1 "$mark") = "$epoch" ]] &&
     tail -n+2 "$mark" | sha256sum --status -c; then return; fi
  lean -j1 -M1850 -DwarningAsError=true -o "$f.tmp.olean" "$f.lean" | tee "$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log"
  if [[ -s "$here/axioms-$f.txt" ]]; then cmp "$here/axioms-$f.txt" "$f.log"; fi
  mv "$f.tmp.olean" "$f.olean"
  { printf '%s\n' "$epoch"; sha256sum "$f.lean" "$f.olean"; } > "$mark.tmp"
  mv "$mark.tmp" "$mark"
}
check Crest138Width16Roots
while read -r f _; do check "$f"; done < "$here/order.txt"
check Crest138Width16AllJobs
check Crest138Width16Verified
