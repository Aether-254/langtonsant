#!/usr/bin/env bash
# Run from any directory. Argument 1: path to the public repository checkout.
# Argument 2 (optional): directory holding Round154RankOneCorridor.lean.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "${1:-.}" && pwd)
source_dir=$(cd "${2:-$here}" && pwd)
mod=Round154RankOneCorridor
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cd "$repo"
export LEAN_PATH="$build"
lean --version | grep -F 'version 4.36.0,'
for f in LangtonsAnt Round62 Round63 Round64 Round65 Round66 Round67 Round68Theta r69_rank_defs; do
  src="artifact/frontiers-2026-12-08/persist-c/$f.lean"
  if [ "$f" = LangtonsAnt ]; then src=LangtonsAnt.lean; fi
  lean -j1 -M1250 -o "$build/$f.olean" "$src" > "$build/$f.log" 2>&1 || { cat "$build/$f.log"; exit 1; }
done
cd "$source_dir"
lean -j1 -M1250 -DwarningAsError=true -o "$build/$mod.olean" "$mod.lean" | tee "$build/gate.log"
python3 - "$mod.lean" "$build/gate.log" <<'PY'
import re, sys
from pathlib import Path
src, log = (Path(p).read_text(encoding="utf-8") for p in sys.argv[1:])
declared = sorted(re.findall(r"^theorem (r154_\w+)", src, re.M))
printed = sorted(re.findall(r"^'LangtonsAnt\.Round154\.(r154_\w+)' (?:does not depend on any axioms|depends on axioms: \[propext, Quot.sound\])$", log, re.M))
if not declared or printed != declared or len(printed) != len(log.splitlines()):
    raise SystemExit("axiom audit FAILED: " + repr((declared, printed)))
print(f"PASS: {len(declared)} declarations, all audited; no Classical.choice")
PY
