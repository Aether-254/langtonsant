#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
[[ $# = 2 ]] || { echo 'Provide precompiled dependency LEAN_PATH and build directory.' >&2; exit 2; }
mkdir -p "$2"
out=$(cd "$2" && pwd)
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
(cd "$here"; sha256sum -c SHA256SUMS.txt)
lean --version | grep -F 'version 4.36.0,'
cp "$here/"*.lean "$out/"
cd "$out"
compile() {
  local f="$1"
  if [[ -f "$f.olean" && -f "$f.verified" ]] && sha256sum -c --status "$f.verified"; then return; fi
  lean -j1 -M1850 -DwarningAsError=true -o "$f.tmp.olean" "$f.lean" | tee "$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log" || exit 1
  if [[ -f "$here/axioms-$f.txt" ]]; then diff -u "$here/axioms-$f.txt" "$f.log"; fi
  mv "$f.tmp.olean" "$f.olean"
  sha256sum "$f.lean" > "$f.verified"
}
for f in WidePairGap WideSeamReserve WideVisitToll WideExact128 WideExact128Work WideExact128Bridge One28Roots; do compile "$f"; done
while read -r f _; do compile "$f"; done < "$here/order.txt"
compile One28AllJobs
compile Exact128Verified
