#!/usr/bin/env python3
"""Make a fresh beta-exposed copy of a pinned Fourteen proof tree."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("base", type=Path, help="unchanged Fourteen checker packet")
ap.add_argument("source", type=Path, help="original generated proof tree (or the compact one)")
ap.add_argument("output", type=Path, help="new directory for the repaired sources")
ap.add_argument("--compact", type=Path, help="compact adapter packet for compact trees")
a = ap.parse_args()
base, src, out = a.base.resolve(), a.source.resolve(), a.output.resolve()
packet = a.compact.resolve() if a.compact else base
here = Path(__file__).resolve().parent

def fingerprint(root):
    return subprocess.check_output([sys.executable, str(base / "fingerprint.py"), str(root)])

if fingerprint(src) != (packet / "generated.sha256").read_bytes():
    raise RuntimeError("unexpected input fingerprint")
name = "FourteenPatternChecked.lean"
text = (src / name).read_bytes()
if hashlib.sha256(text).hexdigest() != "302c7ba4c15481f0d97cc72a48f7a88be64a9d53c3167f9ce8dcd7a870dc12b6":
    raise RuntimeError("unexpected pattern import")
req = "  rw [← Pattern.fastValid_eq]".encode()
assert text.count(req) == 1
text = text.replace(req, b"  change (byPattern i).valid = true\n" + req)
out.mkdir()
(out / "data").symlink_to(os.path.relpath((src / "data").resolve(), out), target_is_directory=True)
for p in [src / "info.json", src / "graph.json", *src.glob("Fourteen*.lean")]:
    if p.name == name:
        (out / name).write_bytes(text)
    else:
        shutil.copyfile(p, out / p.name)
manifest = fingerprint(out)
(out / "generated.sha256").write_bytes(manifest)
sys.stdout.buffer.write(manifest)
