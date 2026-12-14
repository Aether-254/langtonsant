#!/usr/bin/env bash
# Compile only the generic mathematics by default. --all additionally
# generates or checks the pinned table and replays every numeric proof.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
if [[ $# -lt 1 || $# -gt 2 ]]; then echo "Usage: $0 OUTPUT_DIR [--all]" >&2; exit 2; fi
if [[ -n ${2:-} && $2 != --all ]]; then echo "expected --all" >&2; exit 2; fi
mkdir -p "$1"
out=$(cd "$1" && pwd)
mkdir -p "$out/kernel"
export PYTHONDONTWRITEBYTECODE=1
export LEAN_PATH="$out/kernel:${LEAN_PATH:?set absolute LEAN_PATH entries for the compiled dependencies}"
cd "$src"
lean --version | grep -F 'version 4.36.0,'
sha256sum -c SHA256SUMS.txt
for module in FourteenCore FourteenPanel FourteenBook FourteenMarks FourteenGraph \
    FourteenTableClosure FourteenTableShard FourteenQuick FourteenControlRaise; do
  lean -j1 -M${TABLE_MEMORY:-1850} -DwarningAsError=true -o "$out/kernel/$module.olean" "$module.lean"
done
if [[ ${2:-} != --all ]]; then
  echo "Checked only the generic theorem, no numeric acceptance."
  exit 0
fi
if [[ ! -d "$out/table" ]]; then
  bash "$src/emit-table.sh" "$out/table"
fi
cd "$out/table/proof"
python3 "$src/fingerprint.py" . >generated.sha256
cmp "$src/generated.sha256" generated.sha256
python3 -u "$src/build_table.py" --phase all --jobs "${TABLE_JOBS:-1}" --memory "${TABLE_MEMORY:-1850}"
cat proof-logs/FourteenTableFinal.txt

