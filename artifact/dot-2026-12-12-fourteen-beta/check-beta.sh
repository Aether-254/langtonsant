#!/usr/bin/env bash
# Usage: bash check-beta.sh BASE_PACKET OUTPUT [COMPACT_PACKET]
set -euo pipefail
if [[ $# -lt 2 || $# -gt 3 ]]; then
  echo "Usage: $0 BASE_PACKET OUTPUT [COMPACT_PACKET]" >&2
  exit 2
fi
pkg=$(cd "$(dirname "$0")" && pwd)
base=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
if [[ $# == 3 ]]; then compact=$(cd "$3" && pwd); fi
export PYTHONDONTWRITEBYTECODE=1
cd "$pkg"
sha256sum -c SHA256SUMS.txt
bash "$base/check-table.sh" "$out"
export LEAN_PATH="$out/kernel:${LEAN_PATH:?supply absolute entries for the dependencies}"
if [[ ! -d "$out/table" ]]; then
  bash "$base/emit-table.sh" "$out/table"
fi
src="$out/table/proof"
kind=base
args=()
if [[ -n ${compact:-} ]]; then
  (cd "$compact" && sha256sum -c SHA256SUMS.txt)
  if [[ ! -d "$out/compact" ]]; then
    python3 "$compact/adapt_table.py" "$base" "$src" "$out/compact"
  fi
  src="$out/compact"
  kind=compact
  args=(--compact "$compact")
fi
dst="$out/$kind-beta"
if [[ ! -d "$dst" ]]; then
  python3 "$pkg/normalize_table.py" "$base" "$src" "$dst" "${args[@]}"
fi
cd "$dst"
python3 "$base/fingerprint.py" . | cmp - "$pkg/$kind.sha256"
python3 -u "$base/build_table.py" --phase all --jobs "${TABLE_JOBS:-1}" --memory "${TABLE_MEMORY:-1850}"
cat proof-logs/FourteenTableFinal.txt
