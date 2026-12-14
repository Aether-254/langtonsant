#!/usr/bin/env python3
"""Create a new source-only compact row tree. The base table is read-only."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("base", type=Path, help="directory of the original checker packet")
ap.add_argument("source", type=Path, help="pinned original generated proof tree")
ap.add_argument("output", type=Path, help="new compact proof tree")
a = ap.parse_args()
base, src, out = a.base.resolve(), a.source.resolve(), a.output.resolve()
here = Path(__file__).resolve().parent

def fingerprint(root):
    return subprocess.check_output([sys.executable, str(base / "fingerprint.py"), str(root)])

if fingerprint(src) != (base / "generated.sha256").read_bytes():
    raise RuntimeError("wrong base source or binary table")
out.mkdir()
# The literal reader never writes to data/. Keep all 9940 binary witnesses
# shared and byte-identical. Moving either tree requires updating this link.
(out / "data").symlink_to(os.path.relpath(src / "data", out), target_is_directory=True)
shutil.copyfile(src / "info.json", out / "info.json")
plan = json.loads((src / "graph.json").read_text(encoding="utf-8"))
rows = set(dict(plan)["rows"])
if len(rows) != 201:
    raise RuntimeError("unexpected number of row modules")
helpers = ["FourteenDirect", "FourteenDirectRef"]
for name in helpers:
    shutil.copyfile(here / (name + ".lean"), out / (name + ".lean"))
count = 0
for p in sorted(src.glob("Fourteen*.lean")):
    q = out / p.name
    if p.stem not in rows:
        shutil.copyfile(p, q)
        continue
    text = p.read_text(encoding="utf-8")
    if text.count("Covered.of_quick") != 1 or ".quickCheck " not in text:
        raise RuntimeError(f"unexpected checker shape: {p}")
    text = "import FourteenDirectRef\n" + text
    text = text.replace(".quickCheck ", ".compact ").replace("Covered.of_quick", "Covered.of_compact")
    q.write_text(text, encoding="utf-8")
    count += 1
if count != len(rows):
    raise RuntimeError("missing row module")
plan = [["direct-aliases", helpers[:1]], ["compact-adapter", helpers[1:]]] + plan
(out / "graph.json").write_text(json.dumps(plan, separators=(",", ":"))+"\n",encoding="utf-8")
manifest = fingerprint(out)
(out / "generated.sha256").write_bytes(manifest)
sys.stdout.buffer.write(manifest)
