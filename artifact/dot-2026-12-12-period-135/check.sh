#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
[[ $# = 2 ]] || { echo 'Usage: bash check.sh <prerequisite LEAN_PATH> <build directory>' >&2; exit 2; }
mkdir -p "$2"
out=$(cd "$2" && pwd)
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
(cd "$here"; sha256sum -c SHA256SUMS.txt)
lean --version | grep -F 'version 4.36.0,'
mkdir -p "$out/verified"
cp "$here/"*.lean "$out/"
cd "$out"
epoch=$(sha256sum "$here/SHA256SUMS.txt" | cut -d' ' -f1)
compile() {
  local f="$1" mark="verified/$1"
  if [[ -f "$f.olean" && -f "$mark" ]] &&
     [[ $(head -n1 "$mark") = "$epoch" ]] &&
     tail -n+2 "$mark" | sha256sum -c --status; then return; fi
  lean -j1 -M1850 -DwarningAsError=true -o "$f.tmp.olean" "$f.lean" | tee "$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log" || exit 1
  if [[ -f "$here/axioms-$f.txt" ]]; then diff -u "$here/axioms-$f.txt" "$f.log"; fi
  mv "$f.tmp.olean" "$f.olean"
  { printf '%s\n' "$epoch"; sha256sum "$f.lean" "$f.olean"; } > "$mark.tmp"
  mv "$mark.tmp" "$mark"
}
for f in WideExact132W14 WideExact132W14Work WideExact132NarrowBridge Exact132Reduction W132FourteenRoots; do
  compile "$f"
done
while read -r f _; do compile "$f"; done < "$here/order.txt"
compile W132FourteenAllJobs
compile Exact132Verified
