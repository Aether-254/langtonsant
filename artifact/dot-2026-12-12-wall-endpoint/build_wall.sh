#!/usr/bin/env bash
set -euo pipefail
cd "${1:?give generated module directory}"
export LEAN_PATH="$PWD:$LEAN_PATH" LEAN_NUM_THREADS=1
compile() {
  local src="$1"
  local obj="${src%.lean}.olean"
  echo "$(date +%T) $src"
  lean -j1 -M1536 -DwarningAsError=true -o "$obj" "$src"
}
for side in East South; do
  for src in Wall"${side}"Data.lean Wall"${side}"Chunk*.lean Wall"${side}"Final.lean; do
    compile "$src"
  done
done
