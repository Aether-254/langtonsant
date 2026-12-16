#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:${1:?supply paths to prior compiled modules}"
cd "$here"
sha256sum -c SHA256SUMS.txt
while read -r m; do
  printf 'Checking %s\n' "$m"
  python3 "$here/lean-rss-guard.py" 2650000 lean -j1 -M2250 -DwarningAsError=true -o "$work/$m.olean" "$m.lean" | tee "$work/$m.audit"
  ! grep -Eq 'sorryAx|ofReduceBool' "$work/$m.audit" || exit 1
done < order.txt
diff -u axiom-audit.txt "$work/Exact136Checked.audit"
