#!/usr/bin/env bash
# Usage: bash check.sh "$prior" /path/to/empty/build
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 2 || -z "$1" ]]; then
  echo 'Supply an absolute dependency LEAN_PATH and an empty output directory.' >&2
  exit 2
fi
prior=$1
mkdir -p "$2"
build=$(cd "$2" && pwd)
if [[ -n "$(ls -A "$build")" ]]; then
  echo 'Refusing to use a nonempty output directory.' >&2
  exit 2
fi
(cd "$here"; sha256sum -c SHA256SUMS.txt)
lean --version | grep -F 'version 4.36.0,'
export LEAN_PATH="$build:$prior" LEAN_NUM_THREADS=1
cp "$here/"{BasinConeCertified.lean,Order.txt,Generated.sha256} "$build/"
cd "$build"
python3 -B "$here/regenerate_cone.py" --output "$build"
sha256sum -c Generated.sha256
cat "$here/signed80.sha256" "$here/signed81.sha256" | LC_ALL=C sort -k2 | cmp - Generated.sha256
sha256sum --quiet -c "$here/signed80.sha256"
sha256sum --quiet -c "$here/signed81.sha256"
python3 -B "$here/audit_cone.py"
sha256sum -c "$here/Audit.sha256"
sha256sum --quiet -c "$here/program.sha256"
{ cat Order.txt; printf '%s\n' BasinConeCertified AuditBasinConeCertified; } |
  sed 's/$/.lean/' | cmp - <(awk '{print $2}' "$here/program.sha256")
compile() {
  local m=$1
  echo "Checking $m"
  lean -j1 -M1470 -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
  if [[ -s "$m.log" ]]; then
    echo "Unexpected Lean diagnostics in $m.log" >&2
    exit 1
  fi
}
while IFS= read -r m; do compile "$m"; done < Order.txt
compile BasinConeCertified
lean -j1 -M1470 -DwarningAsError=true AuditBasinConeCertified.lean >audit.log
python3 -B "$here/audit_cone.py" --check audit.log | tee fingerprints.txt
diff -u "$here/Expected.txt" fingerprints.txt
echo "Checked output: $build"
