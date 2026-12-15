#!/usr/bin/env bash
# From repo root: bash path/to/check.sh .
# With direct dependencies already visible: bash path/to/check.sh --direct
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
if [[ "${1:-}" != "--direct" ]]; then
  cd "${1:-.}"
  lake build +DelayClock +DelayCross +DelayGuard +DelayNorthTop +DelayPadding +DelayPort +DelayProof +DelayScan +RankedPacked +RankedStrip
  export LEAN_PATH="$PWD/.lake/build/lib/lean"
fi
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:?}"
cd "$dir"
sha256sum -c SHA256SUMS.txt
for m in FarClock FarPort FarWindow FarCharge FarCross FarGuard FarPadding FarView FarProof FarBridge FarWork FarJob000 FarJob001 FarJob002 FarJob003 FarJob004 FarJob005 FarJob006 FarJob007 FarJob008 FarJob009 FarJob010 FarJob011 FarJob012 FarJob013 FarJob014 FarJob015 FarJob016 FarJob017 FarJob018 FarJob019 FarJob020 FarJob021 FarJob022 FarJob023 FarJob024 FarJob025 FarJob026 FarJob027 FarJob028 FarJob029 FarJob030 FarJob031 FarJob032 FarJob033 FarJob034 FarJob035 FarJob036 FarJob037 FarJob038 FarJob039 FarJob040 FarJob041 FarJob042 FarJob043 FarJob044 FarJob045 FarJob046 FarJob047 FarJob048 FarJob049 FarJob050 FarJob051 FarJob052 FarJob053 FarJob054 FarJob055 FarJob056 FarJob057 FarJob058 FarJob059 FarJob060 FarJob061 FarJob062 FarJob063 FarJob064 FarJob065 FarJob066 FarJob067 FarJob068 FarJob069 FarJob070 FarJob071 FarJob072 FarJob073 FarJob074 FarJob075 FarJob076 FarJob077 FarJob078 FarJob079 FarJob080 FarJob081 FarJob082 FarJob083 FarJob084 FarJob085 FarJob086 FarJob087 FarJob088 FarJob089 FarJob090 FarJob091 FarJob092 FarJob093 FarJob094 FarJob095 FarJob096 FarJob097 FarJob098 FarJob099 FarJob100 FarJob101 FarJob102 FarJob103 FarJob104 FarJob105 FarJob106 FarAllJobs FarWidth; do
  echo "Checking $m"
  lean -j1 -M1800 -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
lean -j1 -M1800 -DwarningAsError=true AuditFarWidth.lean | tee "$out/audit"
python3 - "$out/audit" <<'PY'
from pathlib import Path
import re, sys
lines = re.sub(r"\n +", " ", Path(sys.argv[1]).read_text()).splitlines()
assert len(lines) == 208
for line in lines:
    if line.endswith("does not depend on any axioms"):
        continue
    m = re.fullmatch(r".+ depends on axioms: \[(.+)\]", line)
    assert m and set(m[1].split(", ")) <= {"propext", "Quot.sound", "Classical.choice"}, line
PY
python3 -B regenerate_far.py --direct
