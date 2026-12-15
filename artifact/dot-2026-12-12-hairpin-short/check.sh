#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
export LEAN_NUM_THREADS=1
if [[ $# != 1 ]]; then
  echo "Supply the absolute LEAN_PATH for BilateralStreak, BilateralCode, BilateralElbow, HairpinClock and their dependencies." >&2
  exit 2
fi
lean --version | grep -F 'version 4.36.0,'
(cd "$here"; sha256sum -c SHA256SUMS)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cp "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$1"
for f in HairpinRoute HairpinFilter HairpinScreen AuditHairpinShort; do
  lean -j1 -M2180 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
cmp AuditHairpinShort.log "$here/axioms-hairpin-short.txt"
