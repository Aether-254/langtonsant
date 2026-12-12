#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then echo 'Provide the compiled StripOccupancy LEAN_PATH.' >&2; exit 2; fi
lean --version | grep -F 'version 4.36.0,'
out=$(mktemp -d); trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$1"
cp "$here/"*.lean "$out/"
cd "$out"
for f in StripEndpoint StripParity StripWitness StripSmall; do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean"
done
for f in AuditStripParity AuditStripWitness AuditStripSmall; do
  lean -j1 -M1536 -DwarningAsError=true "$f.lean" | tee "$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log" || exit 1
  diff -u "$here/axioms-$f.txt" "$f.log"
done
