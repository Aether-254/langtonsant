#!/usr/bin/env bash
# No network access. All persistent outputs are under a new directory supplied
# by the caller. Run the separate Lean build to obtain actual proof acceptance.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
if [[ $# -ne 1 ]]; then echo "Usage: $0 NEW_OUTPUT_DIR" >&2; exit 2; fi
mkdir "$1"
out=$(cd "$1" && pwd)
mkdir "$out"/{tools,search,proof}
export PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C
cd "$out/tools"
for module in lamBudDump lamPareto lamImprove lamObs lamExport lamPrice checkTable; do
  "${CXX:-g++}" -std=c++20 -O3 "$src/$module.cpp" -o "$module"
done
if [[ -n ${ANT_MAX_KIB:-} ]]; then ulimit -v "$ANT_MAX_KIB"; fi
cd "$out/search"
mkdir new
"$out/tools/lamBudDump" 3 43 >search.log 2>&1
grep 'CLOSED' search.log
"$out/tools/lamPareto" >trim.log 2>&1
grep '^total=' trim.log
"$out/tools/lamImprove" >improve.log 2>&1
grep -E '^trials=|^PASS|^live-stat ' improve.log
cd new
cp ../index.raw index.raw
"$out/tools/lamObs" >obs.log 2>&1
grep '^PASS' obs.log
python3 "$src/prep_lookup.py" .
"$out/tools/lamExport" >export.log 2>&1
grep '^exported=' export.log
"$out/tools/lamPrice" >price.log 2>&1
grep '^rank=32 ' price.log
python3 "$src/make_table.py" . "$out/proof"
python3 "$src/make_graph.py" . "$out/proof"
cd "$out/proof"
python3 "$src/fingerprint.py" . >generated.sha256
cmp "$src/generated.sha256" generated.sha256
"$out/tools/checkTable" >preflight.log 2>&1
cat preflight.log
echo "Numerical preflight only. No Lean proof has been checked by this command."
