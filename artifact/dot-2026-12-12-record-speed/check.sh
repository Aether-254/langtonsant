#!/usr/bin/env bash
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
repo="${1:-$(pwd)}"
cd "$repo"
repo="$(pwd)"
lake build +RecordPair
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$repo/.lake/build/lib/lean"
cd "$dir"
for m in RecordDeadline RecordTriple RecordSpeed RecordThirty; do
  lean -j1 -M1460 -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
lean -j1 -M1460 -DwarningAsError=true AuditRecord.lean

