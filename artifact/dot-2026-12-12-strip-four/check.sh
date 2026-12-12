#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then echo 'Provide the compiled StripMark LEAN_PATH.' >&2; exit 2; fi
lean --version | grep -F 'version 4.36.0,'
out=$(mktemp -d); trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$1"
cp "$here/"*.lean "$out/"
cd "$out"
for f in StripFourTrie StripFourPass StripFourRow StripFourTrace StripFourCuts StripFourBound StripFourEnd StripFourSharp; do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log" || exit 1
done
for f in AuditStripFour AuditStripFourSharp; do
  lean -j1 -M1536 -DwarningAsError=true "$f.lean" | tee "$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log" || exit 1
  diff -u "$here/axioms-$f.txt" "$f.log"
done
diff -u "$here/axioms-StripFourEnd.txt" StripFourEnd.log
