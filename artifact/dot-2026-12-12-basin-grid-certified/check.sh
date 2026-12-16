#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 2 || -z "$1" ]]; then
  echo 'Supply LEAN_PATH with GridRemote and OctCertified, and an empty output directory.' >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
prior=$1
mkdir -p "$2"
out=$(cd "$2" && pwd)
if [[ -n "$(ls -A "$out")" ]]; then echo 'Output directory is not empty.' >&2; exit 2; fi
(cd "$here"; sha256sum -c SHA256SUMS.txt)
lean --version | grep -F 'version 4.36.0,'
export LEAN_PATH="$out:$prior" LEAN_NUM_THREADS=1
cp "$here/BasinGridCertified.lean" "$out/"
cd "$out"
lean -j1 -M1470 -DwarningAsError=true -o BasinGridCertified.olean BasinGridCertified.lean | tee audit.log
python3 -B - <<'PY'
from pathlib import Path
import re
reports=re.sub(r'\n +',' ',Path('audit.log').read_text()).splitlines()
names=['eight_after','eight_outside']
if len(reports)!=2:
    raise SystemExit('unexpected output count')
for n,line in zip(names,reports):
    name='LangtonsAnt.Basin.Grid.'+n
    front="'"+name+"' depends on axioms: "
    if not line.startswith(front):
        raise SystemExit(line)
    m=re.fullmatch(r'\[(.+)\]',line.removeprefix(front))
    if not m or set(m.group(1).split(', '))-{'propext','Classical.choice','Quot.sound'}:
        raise SystemExit(line)
PY
