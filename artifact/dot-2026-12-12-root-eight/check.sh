#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then
  echo 'Supply precompiled RootUniform and its dependencies in an absolute colon-separated LEAN_PATH.' >&2
  exit 2
fi
lean --version | grep -F 'version 4.36.0,'
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$1"
cp "$here/"*.lean "$here/split.py" "$out/"
cd "$out"
python3 split.py
cmp "$here/RootEightCert.lean" RootEightCert.lean
for f in RootPartial RootSearch RootTape RootCredit RootCeiling RootPacket RootPlayback RootExamples RootEightCert RootEight; do
  cap=1450
  if [[ "$f" = RootEightCert || "$f" = RootExamples ]]; then cap=2100; fi
  lean -j1 -M"$cap" -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log" || exit 1
done
lean -j1 -M1450 -DwarningAsError=true AuditRootEight.lean | tee audit.log
! grep -Eq 'sorryAx|ofReduceBool' audit.log || exit 1
diff -u "$here/axioms.txt" audit.log
