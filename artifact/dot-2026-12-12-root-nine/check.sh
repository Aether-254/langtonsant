#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then
  echo 'Supply precompiled RootEight and its dependencies in an absolute colon-separated LEAN_PATH.' >&2
  exit 2
fi
lean --version | grep -F 'version 4.36.0,'
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$1"
cp "$here/"*.lean "$here/profile.py" "$out/"
cd "$out"
python3 profile.py
for f in ProfileBatch*.lean ProfileCert.lean; do
  cmp "$here/$f" "$f"
done
for f in RootProfile ProfileJoin ProfileWhite ProfileAdmit ProfileQuota ProfileDeadline \
         RootSpacing RootInterpolation RootLines ProfileSamples \
         ProfileBatch{00..06} ProfileCert RootNine; do
  cap=1450
  if [[ "$f" = ProfileBatch* || "$f" = ProfileSamples || "$f" = ProfileCert ]]; then cap=2100; fi
  lean -j1 -M"$cap" -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log" || exit 1
done
lean -j1 -M1450 -DwarningAsError=true AuditRootNine.lean | tee audit.log
! grep -Eq 'sorryAx|ofReduceBool' audit.log || exit 1
diff -u "$here/axioms.txt" audit.log
