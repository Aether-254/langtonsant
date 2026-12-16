#!/usr/bin/env bash
# From repo root: bash path/to/check.sh .
# With direct dependencies already visible: bash path/to/check.sh --direct
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
if [[ "${1:-}" != "--direct" ]]; then
  cd "${1:-.}"
  lake build +CyanProof +CyanSchedule +ShoalCertified +ShoalClear +ShoalScale +SwellDensity
  export LEAN_PATH="$PWD/.lake/build/lib/lean"
fi
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:?}"
cd "$dir"
sha256sum -c SHA256SUMS.txt
for m in AmberSchedule AmberPrefix AmberBound AmberFace AmberTilt AmberSlope AmberBatch000 AmberBatch008 AmberBatch016 AmberBatch024 AmberBatch032 AmberBatch040 AmberBatch048 AmberBatch056 AmberBatch062 AmberBatch070 AmberBatch076 AmberBatch082 AmberBatch086 AmberBatch094 AmberBatch099 AmberBatch105 AmberBatch113 AmberBatch121 AmberBatch129 AmberBatch136 AmberBatch142 AmberBatch150 AmberBatch158 AmberBatch164 AmberBatch172 AmberBatch180 AmberBatch187 AmberBatch193 AmberBatch199 AmberBatch206 AmberBatch213 AmberChecked AmberCertified; do
  echo "Checking $m"
  lean -j1 -M1800 -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
lean -j1 -M1800 -DwarningAsError=true AuditAmber.lean | tee "$out/audit"
python3 - "$out/audit" <<'PY'
from pathlib import Path
import re, sys
lines = re.sub(r"\n +", " ", Path(sys.argv[1]).read_text()).splitlines()
assert len(lines) == 250
for line in lines:
    if line.endswith("does not depend on any axioms"):
        continue
    m = re.fullmatch(r".+ depends on axioms: \[(.+)\]", line)
    assert m and set(m[1].split(", ")) <= {"propext", "Quot.sound", "Classical.choice"}, line
PY
python3 -B regenerate_amber.py --direct
