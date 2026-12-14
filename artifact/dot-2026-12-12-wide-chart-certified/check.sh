#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
[[ $# = 1 ]] || { echo 'Supply precompiled balanced-clock and rank-chart dependencies.' >&2; exit 2; }
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
(cd "$here"; sha256sum -c SHA256SUMS.txt)
lean --version | grep -F 'version 4.36.0,'
cp "$here/"*.lean "$out/"
cd "$out"
compile() {
  local m=$1
  lean -j1 -M2200 -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$m.log" || exit 1
}
compile DeepRoots
while read -r m _; do compile "$m"; done < "$here/order.txt"
compile DeepChartOnly
compile DeepChartCertified
diff -u "$here/axioms.txt" DeepChartCertified.log
