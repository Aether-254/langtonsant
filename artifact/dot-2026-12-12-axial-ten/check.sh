#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then
  echo 'Provide the precompiled AxialNinePair, PocketUniform and dependencies in a colon-separated absolute LEAN_PATH.' >&2
  exit 2
fi
lean --version | grep -F 'version 4.36.0,'
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$1"
cp "$here/"*.lean "$out/"
python3 "$here/gen_ten.py" "$out"
cd "$out"
check() {
  local f="$1"
  echo "checking $f"
  lean -j1 -M1850 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log" || exit 1
}
for part in Bits Flow Check Geometry Phase Dock Fly Barrier Traversal Span; do
  check "Ten$part"
done
while read -r f; do check "$f"; done < modules
check TenProof
check TenBudget
lean -j1 -M1850 -DwarningAsError=true AuditTen.lean | tee audit.log
! grep -Eq 'sorryAx|ofReduceBool' audit.log || exit 1
diff -u "$here/axioms.txt" audit.log
