#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
export LEAN_NUM_THREADS=1
cd "$repo"
lean --version | grep -F 'version 4.36.0,'
(cd "$here"; sha256sum -c SHA256SUMS)
lake build +DelayedHighway +TimeReversal +EntranceChecker
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cp "$repo/artifact/dot-2026-12-12-onset-pairs/"Onset*.lean "$build/"
cp "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in OnsetTheory OnsetTable OnsetCases BilateralWord BilateralTwin BilateralFacing AuditBilateral; do
  lean -j1 -M2180 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
cmp AuditBilateral.log "$here/axioms-bilateral.txt"
