#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
[[ $# = 2 || $# = 3 ]] || { echo 'Usage: bash check.sh PRIOR_PATH OUTPUT [--preflight]'; exit 2; }
[[ -z ${3:-} || ${3:-} = --preflight ]] || exit 2
mkdir -p "$2"; out=$(cd "$2" && pwd)
(cd "$here"; sha256sum -c --strict SHA256SUMS.txt)
cp "$here/"*.lean "$out/"
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
cd "$out"
lean --version | grep -F 'version 4.36.0,'
compile() {
  local f="$1"
  lean -j1 -M1950 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if [[ -f "$here/axioms-$f.txt" ]]; then cmp "$here/axioms-$f.txt" "$f.log"; else test ! -s "$f.log"; fi
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log" || exit 1
}
compile Shared27Data
for p in 140 144; do
  for f in Wide${p}Sight Wide${p}Budgets Wide${p}Coverage Paired${p}Chart Paired${p}CutBudget Paired${p}CutBudgetWork Paired${p}Bridge Paired${p}Replay; do
    compile "$f"
  done
  if [[ ${3:-} = --preflight ]]; then
    mkdir -p "p$p"
    lean -j1 -M1950 -DwarningAsError=true --run "Paired${p}Dump.lean" > "p$p/trace.txt"
    ! grep -Eq 'uncovered valid prefix|unexpected complete survivor|error:' "p$p/trace.txt" || exit 1
    python3 -B "$here/certgen.py" "$p" --trace "p$p/trace.txt" --out "p$p/generated"
  fi
done
if [[ ${3:-} = --preflight ]]; then
  sha256sum -c --strict "$here/preflights.sha256"
  echo 'Interpreted preflight; generated numerical partitions have not been checked.'
fi
