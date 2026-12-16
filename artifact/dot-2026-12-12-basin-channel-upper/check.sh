#!/usr/bin/env bash
# Rebuild and audit the one-sign proof in a fresh directory.
set -euo pipefail
LC_ALL=C
export LC_ALL
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 2 || -z "$1" ]]; then
  echo 'Supply the prerequisite absolute LEAN_PATH and an empty output directory.' >&2
  exit 2
fi
prior=$1
mkdir -p "$2"
build=$(cd "$2" && pwd)
if [[ -n "$(ls -A "$build")" ]]; then
  echo 'Refusing to use a nonempty output directory.' >&2
  exit 2
fi
(cd "$here" && sha256sum --quiet -c SHA256SUMS.txt)
lean --version | grep -F 'version 4.36.0,'
export LEAN_PATH="$build:$prior" LEAN_NUM_THREADS=1
cd "$build"
for f in true_plain true_sample true_pack; do
  python3 -B "$here/$f.py" --output .
  python3 -B "$here/$f.py" --direct
done
sha256sum --quiet -c "$here/Generated.sha256"
sha256sum --quiet -c "$here/Program.sha256"
sort -k2 "$here/Program.sha256" | cmp - "$here/Generated.sha256"
ls -1 *.lean | cmp - <(awk '{print $2}' "$here/Generated.sha256")
awk '{print $2}' "$here/Program.sha256" | while IFS= read -r src; do
  python3 -B -c 'import shutil,sys;sys.exit("Require at least 1.5 GiB free disk") if shutil.disk_usage(".").free < 1536*1024**2 else None'
  m="${src%.lean}"
  echo "Checking $m"
  lean -j1 -M1470 -DwarningAsError=true -o "$m.olean" "$src" > "$m.log" 2>&1 || { cat "$m.log";exit 1; }
  if [[ "$m" != AuditBasinChannelUpper && -s "$m.log" ]]; then
    echo "Unexpected Lean output in $m.log" >&2
    cat "$m.log"
    exit 1
  fi
done
python3 -B "$here/true_audit.py" AuditBasinChannelUpper.log
sha256sum --quiet -c "$here/Audit.sha256"
echo "Upper-sign checked output: $build"
