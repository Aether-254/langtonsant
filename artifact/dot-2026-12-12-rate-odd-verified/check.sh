#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then
  echo "Usage: $0 <absolute-colon-separated-LEAN_PATH> | $0 --sources" >&2
  exit 2
fi
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cd "$out"
cp "$here/make_odd.py" .
python3 -B make_odd.py >plan.log
python3 - "$here/generated.sha256" <<'PY'
from hashlib import sha256
from pathlib import Path
import sys
names = Path("modules.txt").read_text().splitlines()
if names[-1] != "OddChecked" or len(names) != len(set(names)):
    raise SystemExit("Bad module list")
files = ["make_odd.py", "modules.txt", "cost.txt", "plan.log", *(n+".lean" for n in names)]
actual = [f"{sha256(Path(f).read_bytes()).hexdigest()}  {f}" for f in files]
if actual != Path(sys.argv[1]).read_text().splitlines():
    raise SystemExit("Regenerated inputs differ from generated.sha256")
print(f"Matched {len(names)} generated Lean files, generator and three planning logs.")
PY
cat plan.log
if [[ $1 == --sources ]]; then exit 0; fi
cp "$here"/Odd{Compare,Mismatch,Verified}.lean .
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
while IFS= read -r m; do
  echo "Checking $m" >&2
  lean -j1 -M1750 -DwarningAsError=true -o "$m.olean" "$m.lean" >actual.log || {
    cat actual.log >&2; exit 1;
  }
  if grep -Eq 'sorryAx|ofReduceBool' actual.log; then exit 1; fi
  case "$m" in
    OddChecked|OddCompare|OddMismatch|OddVerified)
      diff -u "$here/axioms-$m.txt" actual.log
      cat actual.log ;;
    *) test ! -s actual.log ;;
  esac
done < <(cat modules.txt; printf '%s\n' OddCompare OddMismatch OddVerified)
