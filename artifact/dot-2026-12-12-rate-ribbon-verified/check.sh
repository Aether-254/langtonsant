#!/usr/bin/env bash
# Replay the untrusted generator, then all the kernel proofs. No imported
# generated products or native decision procedures are used.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then
  echo "Usage: $0 <absolute-colon-separated-LEAN_PATH>  |  $0 --sources" >&2
  exit 2
fi
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cd "$out"
cp "$here/make_ribbon.py" .
python3 -B make_ribbon.py >plan.log
python3 - "$here/generated.sha256" <<'PY'
from hashlib import sha256
from pathlib import Path
import sys
names = Path("modules.txt").read_text().splitlines()
assert names[-1] == "RibbonCertificate" and len(names) == len(set(names))
files = ["make_ribbon.py", "modules.txt", "cost.txt", "plan.log", *(n+".lean" for n in names)]
actual = [f"{sha256(Path(f).read_bytes()).hexdigest()}  {f}" for f in files]
if actual != Path(sys.argv[1]).read_text().splitlines():
    raise SystemExit("Regenerated ribbon inputs differ from generated.sha256")
print(f"Matched {len(names)} generated Lean files, generator and three planning logs.")
PY
if [[ $1 == --sources ]]; then exit 0; fi
for m in RibbonVerified RibbonPlans RibbonCompactVerified RibbonWitness; do
  cp "$here/$m.lean" .
done
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
while IFS= read -r m; do
  echo "Checking $m" >&2
  lean -j1 -M1750 -DwarningAsError=true -o "$m.olean" "$m.lean" >actual.log || {
    cat actual.log >&2; exit 1;
  }
  if grep -Eq 'sorryAx|ofReduceBool' actual.log; then exit 1; fi
  case "$m" in
    RibbonCertificate|RibbonVerified|RibbonPlans|RibbonCompactVerified)
      diff -u "$here/axioms-$m.txt" actual.log
      cat actual.log ;;
    RibbonProofP2_*|RibbonProofN2_*)
      # Progress markers for the short, densely populated cards.
      if grep -Evq '^LangtonsAnt\.FinitePassage\.Span\.Ribbon\.Paint\.Plates\.hit[PN]2_[0-9]+ : leg[PN]2\.pass [0-9]+$' actual.log; then
        cat actual.log >&2; exit 1
      fi ;;
    *) test ! -s actual.log ;;
  esac
done < <(cat modules.txt; printf '%s\n' RibbonVerified RibbonPlans RibbonCompactVerified RibbonWitness)
