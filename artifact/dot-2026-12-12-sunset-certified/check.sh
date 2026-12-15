#!/usr/bin/env bash
# From repo root: bash path/to/check.sh .
# With direct dependencies already visible: bash path/to/check.sh --direct
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
if [[ "${1:-}" != "--direct" ]]; then
  cd "${1:-.}"
  lake build +DuskCertified +DuskImpact +DuskPay +DuskProbe +LagoonLedger +TwinCuts +TwinGeometry
  export LEAN_PATH="$PWD/.lake/build/lib/lean"
fi
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:?}"
cd "$dir"
sha256sum -c SHA256SUMS.txt
for m in SunsetSweep SunsetSchedule SunsetPair SunsetPay SunsetParity SunsetBalance SunsetScale SunsetSharp SunsetBatch000 SunsetBatch008 SunsetBatch016 SunsetBatch024 SunsetBatch032 SunsetBatch039 SunsetBatch046 SunsetBatch054 SunsetBatch061 SunsetBatch069 SunsetBatch077 SunsetBatch084 SunsetBatch092 SunsetChecked SunsetCertified; do
  echo "Checking $m"
  lean -j1 -M1800 -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
lean -j1 -M1800 -DwarningAsError=true AuditSunset.lean | tee "$out/audit"
python3 - "$out/audit" <<'PY'
from pathlib import Path
import re, sys
lines = re.sub(r"\n +", " ", Path(sys.argv[1]).read_text()).splitlines()
assert len(lines) == 147
for line in lines:
    if line.endswith("does not depend on any axioms"):
        continue
    m = re.fullmatch(r".+ depends on axioms: \[(.+)\]", line)
    assert m and set(m[1].split(", ")) <= {"propext", "Quot.sound", "Classical.choice"}, line
PY
python3 -B regenerate_sunset.py --direct
