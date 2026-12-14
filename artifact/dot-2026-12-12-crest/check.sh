#!/usr/bin/env bash
# From repo root: bash path/to/check.sh .
# With direct dependencies already visible: bash path/to/check.sh --direct
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
if [[ "${1:-}" != "--direct" ]]; then
  cd "${1:-.}"
  lake build +DelayRank +RankedSlots +BulkCorrect +RankedProject +RankedPeek \
    +RankedExplore +VaultWall +OddTransit +DawnCertified
  export LEAN_PATH="$PWD/.lake/build/lib/lean"
fi
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:?}"
cd "$dir"
sha256sum -c SHA256SUMS.txt
for m in TriadRank TriadTransfer TriadStrip TriadMass TriadTable TriadProject \
  TriadShape TriadReserve TriadCanonical TriadChart TriadScan TriadCodes TriadWork \
  $(cut -d' ' -f1 order_top.txt) TriadTop VaultCore VaultRows VaultPorts \
  VaultStrip VaultMass VaultShape VaultProof VaultCover VaultGeometry VaultFloor \
  $(cut -d' ' -f1 order_floor.txt) FloorChecked VaultBottom VaultBound \
  VaultPairs VaultPhysical VaultCrest; do
  echo "Checking $m"
  lean -j1 -M1800 -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
lean -j1 -M1800 -DwarningAsError=true AuditCrest.lean | tee "$out/audit"
python3 - "$out/audit" <<'PY'
from pathlib import Path
import re, sys
lines = Path(sys.argv[1]).read_text().splitlines()
assert len(lines) == 256
for line in lines:
    if line.endswith("does not depend on any axioms"):
        continue
    m = re.fullmatch(r".+ depends on axioms: \[(.+)\]", line)
    assert m and set(m[1].split(", ")) <= {"propext", "Quot.sound", "Classical.choice"}, line
PY
python3 -B regenerate_triad.py --direct
python3 -B regenerate_floor.py --direct
