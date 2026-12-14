#!/usr/bin/env bash
# Usage: bash check-compact.sh BASE_PACKET OUTPUT [--all]
set -euo pipefail
if [[ $# -lt 2 || $# -gt 3 ]]; then echo "Usage: $0 BASE_PACKET OUTPUT [--all]" >&2; exit 2; fi
if [[ -n ${3:-} && $3 != --all ]]; then echo "expected --all" >&2; exit 2; fi
pkg=$(cd "$(dirname "$0")" && pwd)
base=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
export PYTHONDONTWRITEBYTECODE=1
cd "$pkg"
sha256sum -c SHA256SUMS.txt
bash "$base/check-table.sh" "$out"
export LEAN_PATH="$out/kernel:${LEAN_PATH:?use absolute entries for the release dependencies}"
if [[ ${3:-} != --all ]]; then
  mkdir -p "$out/adapters"
  export LEAN_PATH="$out/adapters:$LEAN_PATH"
  for mod in FourteenDirect FourteenDirectRef; do
    lean -j1 "-M${TABLE_MEMORY:-1850}" -DwarningAsError=true -o "$out/adapters/$mod.olean" "$mod.lean"
  done
  echo "Checked compact adapter only, no numerical acceptance."
  exit 0
fi
if [[ ! -d "$out/table" ]]; then
  bash "$base/emit-table.sh" "$out/table"
fi
if [[ ! -d "$out/compact" ]]; then
  python3 "$pkg/adapt_table.py" "$base" "$out/table/proof" "$out/compact"
fi
cd "$out/compact"
python3 "$base/fingerprint.py" . >generated.sha256
cmp "$pkg/generated.sha256" generated.sha256
python3 -u "$base/build_table.py" --phase all --jobs "${TABLE_JOBS:-1}" --memory "${TABLE_MEMORY:-1850}"
cat proof-logs/FourteenTableFinal.txt
