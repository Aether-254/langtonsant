#!/usr/bin/env bash
# From repo root: bash path/to/check.sh .
# With direct dependencies already visible: bash path/to/check.sh --direct
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
if [[ "${1:-}" != "--direct" ]]; then
  cd "${1:-.}"
  lake build +BlankHighway +ChartWork +Dawn128Verified +DiagonalFrame +Exact128Verified +FlintMass +OddTransit +Period104Verified +SparkMass +TwoCellDiagonalExtremal +VaultTwo +VaultWall +WideRelabel
  export LEAN_PATH="$PWD/.lake/build/lib/lean"
fi
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:?}"
cd "$dir"
sha256sum -c SHA256SUMS.txt
for m in TwinClock TwinTransfer TwinStrip TwinMass TwinFace TwinBudget TwinSearch TwinProof TwinGeometry TwinRotate TwinSharp TwinPhysical FlintTwin SparkTwin TwinJob000 TwinJob001 TwinJob002 TwinJob003 TwinJob004 TwinJob005 TwinUpper TwinJob006 TwinJob007 TwinJob008 TwinJob009 TwinJob010 TwinJob011 TwinJob012 TwinJob013 TwinJob014 TwinJob015 TwinJob016 TwinJob017 TwinJob018 TwinJob019 TwinJob020 TwinJob021 TwinJob022 TwinJob023 TwinJob024 TwinJob025 TwinJob026 TwinJob027 TwinJob028 TwinJob029 TwinJob030 TwinJob031 TwinJob032 TwinJob033 TwinJob034 TwinJob035 TwinJob036 TwinJob037 TwinJob038 TwinJob039 TwinJob040 TwinJob041 TwinJob042 TwinJob043 TwinJob044 TwinJob045 TwinJob046 TwinJob047 TwinJob048 TwinJob049 TwinJob050 TwinJob051 TwinJob052 TwinJob053 TwinJob054 TwinJob055 TwinJob056 TwinJob057 TwinJob058 TwinJob059 TwinJob060 TwinJob061 TwinJob062 TwinJob063 TwinJob064 TwinJob065 TwinJob066 TwinJob067 TwinJob068 TwinJob069 TwinJob070 TwinJob071 TwinJob072 TwinJob073 TwinJob074 TwinJob075 TwinJob076 TwinJob077 TwinJob078 TwinJob079 TwinJob080 TwinJob081 TwinJob082 TwinJob083 TwinJob084 TwinJob085 TwinJob086 TwinJob087 TwinJob088 TwinJob089 TwinJob090 TwinJob091 TwinJob092 TwinJob093 TwinJob094 TwinJob095 TwinJob096 TwinJob097 TwinJob098 TwinJob099 TwinJob100 TwinJob101 TwinJob102 TwinJob103 TwinJob104 TwinJob105 TwinJob106 TwinJob107 TwinJob108 TwinJob109 TwinJob110 TwinJob111 TwinJob112 TwinJob113 TwinJob114 TwinJob115 TwinJob116 TwinJob117 TwinJob118 TwinJob119 TwinJob120 TwinJob121 TwinJob122 TwinJob123 TwinJob124 TwinJob125 TwinJob126 TwinJob127 TwinJob128 TwinJob129 TwinJob130 TwinJob131 TwinJob132 TwinJob133 TwinJob134 TwinJob135 TwinJob136 TwinJob137 TwinJob138 TwinJob139 TwinJob140 TwinJob141 TwinJob142 TwinJob143 TwinJob144 TwinJob145 TwinJob146 TwinJob147 TwinJob148 TwinJob149 TwinJob150 TwinChecked TwinCuts TwinCertified; do
  echo "Checking $m"
  lean -j1 -M1800 -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
lean -j1 -M1800 -DwarningAsError=true AuditTwin.lean | tee "$out/audit"
python3 - "$out/audit" <<'PY'
from pathlib import Path
import re, sys
lines = re.sub(r"\n +", " ", Path(sys.argv[1]).read_text()).splitlines()
assert len(lines) == 276
for line in lines:
    if line.endswith("does not depend on any axioms"):
        continue
    m = re.fullmatch(r".+ depends on axioms: \[(.+)\]", line)
    assert m and set(m[1].split(", ")) <= {"propext", "Quot.sound", "Classical.choice"}, line
PY
python3 -B regenerate_twin.py --direct
