#!/usr/bin/env bash
# From repo root: bash path/to/check.sh .
# With direct dependencies already visible: bash path/to/check.sh --direct
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
if [[ "${1:-}" != "--direct" ]]; then
  cd "${1:-.}"
  lake build +DuskImpact +DuskProbe +Exact132Verified +LagoonCertified
  export LEAN_PATH="$PWD/.lake/build/lib/lean"
fi
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:?}"
cd "$dir"
sha256sum -c SHA256SUMS.txt
for m in DuskPay DuskJob000 DuskJob001 DuskJob002 DuskJob003 DuskJob004 DuskJob005 DuskJob006 DuskJob007 DuskJob008 DuskJob009 DuskJob010 DuskJob011 DuskJob012 DuskJob013 DuskJob014 DuskJob015 DuskJob016 DuskJob017 DuskJob018 DuskJob019 DuskJob020 DuskJob021 DuskJob022 DuskJob023 DuskJob024 DuskJob025 DuskJob026 DuskJob027 DuskJob028 DuskJob029 DuskJob030 DuskPack031 DuskPack034 DuskPack037 DuskPack039 DuskPack041 DuskPack045 DuskPack047 DuskPack049 DuskPack053 DuskPack056 DuskPack058 DuskPack060 DuskPack063 DuskPack067 DuskPack071 DuskPack075 DuskPack079 DuskJob081 DuskPack082 DuskPack084 DuskPack088 DuskPack090 DuskPack092 DuskPack094 DuskPack096 DuskPack100 DuskPack102 DuskPack105 DuskJob108 DuskPack109 DuskPack112 DuskPack114 DuskPack117 DuskPack121 DuskBatch125 DuskBatch133 DuskBatch141 DuskBatch147 DuskBatch155 DuskBatch162 DuskBatch169 DuskBatch177 DuskBatch185 DuskBatch191 DuskBatch195 DuskBatch201 DuskBatch209 DuskBatch217 DuskBatch224 DuskBatch229 DuskBatch237 DuskBatch242 DuskChecked DuskCertified; do
  echo "Checking $m"
  lean -j1 -M1800 -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
lean -j1 -M1800 -DwarningAsError=true AuditDuskClosed.lean | tee "$out/audit"
python3 - "$out/audit" <<'PY'
from pathlib import Path
import re, sys
lines = re.sub(r"\n +", " ", Path(sys.argv[1]).read_text()).splitlines()
assert len(lines) == 259
for line in lines:
    if line.endswith("does not depend on any axioms"):
        continue
    m = re.fullmatch(r".+ depends on axioms: \[(.+)\]", line)
    assert m and set(m[1].split(", ")) <= {"propext", "Quot.sound", "Classical.choice"}, line
PY
python3 -B regenerate_dusk.py --direct
