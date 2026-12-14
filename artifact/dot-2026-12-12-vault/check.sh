#!/usr/bin/env bash
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
if [[ "${1:-}" != --direct ]]; then
  cd "${1:-$(pwd)}"
  lake build +WideHorizon +RankedSeven
  export LEAN_PATH="$PWD/.lake/build/lib/lean"
fi
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:-}"
cd "$dir"
for m in VaultTime VaultWindow VaultWall VaultTwo; do
  lean -j1 -M1480 -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
lean -j1 -M1480 -DwarningAsError=true AuditVault.lean
