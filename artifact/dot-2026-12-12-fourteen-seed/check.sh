#!/usr/bin/env bash
set -euo pipefail
p=$(cd "$(dirname "$0")" && pwd)
: "${1:?provide the absolute colon-separated prerequisite LEAN_PATH}"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
(cd "$p"; sha256sum -c SHA256SUMS.txt)
export LEAN_PATH="$out:$1"
cp "$p/"*.lean "$out"/
cd "$out"
lean --version | grep -F 'version 4.36.0,'
for f in FourteenSeed FourteenVisibleSeed FourteenReplay; do
  lean -j1 -M1850 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  cmp "$p/axioms-$f.txt" "$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log"
done
