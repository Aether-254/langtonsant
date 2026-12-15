#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then
  echo 'Supply AdaptiveCheck, PeelLists and dependencies via an absolute LEAN_PATH.' >&2
  exit 2
fi
lean --version | grep -F 'version 4.36.0,'
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$1"
cp "$here/"*.lean "$here/book.py" "$out/"
cd "$out"
python3 book.py
sha256sum -c "$here/generated-SHA256SUMS.txt"
for f in BookChart BookClock BookCharge BookInk BookSound BookUpper BookJoin BookReplay BookExact BookLines BookPressure BookWitness BookTail BookSlope BookCorners BookTrials BookBatch{00..07} BookCert TraceBook; do
  lean -j1 -M2150 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log" || exit 1
done
lean -j1 -M2150 -DwarningAsError=true AuditTraceBook.lean | tee audit.log
! grep -Eq 'sorryAx|ofReduceBool' audit.log || exit 1
diff -u "$here/axioms.txt" audit.log
