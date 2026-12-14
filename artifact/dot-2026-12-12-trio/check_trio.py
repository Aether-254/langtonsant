#!/usr/bin/env python3
"""Replay the three-column proof in a new directory with prebuilt imports on LEAN_PATH."""
from pathlib import Path
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import time

from make_trio import generate, NS

START = ["Gate", "Check", "Stages", "Entry", "Project", "Motion", "Sound", "Cover", "Decode"]
END = ["Codes", "Metrics", "PhysicalBase", "Physical"]
SOURCE = Path(__file__).resolve().parent
AUDIT = [NS.rsplit(".", 1)[0] + ".sound"] + [
    NS + "." + name for name in [
        "closed", "size", "nodup", "trimmed_size", "trimmed_nodup", "stats_checked",
        "endpoint", "capacity12", "record13"]]


def prepare(out):
    out.mkdir(exist_ok=True, parents=True)
    if any(out.iterdir()):
        raise SystemExit("--out must name a new or empty directory")
    generate(out)
    for suffix in START + END:
        shutil.copyfile(SOURCE / ("Tri" + suffix + ".lean"),
                        out / ("Tri" + suffix + ".lean"))
    audit = ["import TriPhysical"] + ["#print axioms " + name for name in AUDIT]
    (out / "TriAudit.lean").write_text("\n".join(audit) + "\n")
    rows = sorted(p.stem for p in out.glob("TriRows*.lean"))
    leaves = sorted(p.stem for p in out.glob("TriLeaf*.lean"))
    if (len(rows),len(leaves)) != (28,301):
        raise RuntimeError("incorrect module count")
    mods = ["Tri" + suffix for suffix in START] + rows + ["TriData"] + leaves + [
        "TriAll"] + ["Tri" + suffix for suffix in END] + ["TriAudit"]
    if set(mods) != {p.stem for p in out.glob("Tri*.lean")}:
        raise RuntimeError("incomplete module list")
    manifest = "".join(hashlib.sha256(p.read_bytes()).hexdigest() + "  " + p.name + "\n"
                       for p in sorted(out.glob("Tri*.lean")))
    (out / "sources.sha256").write_text(manifest)
    print("source manifest sha256:", hashlib.sha256(manifest.encode()).hexdigest(), flush=True)
    return mods


def replay(out, mods, limit):
    paths = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep)
             if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *paths]), LEAN_NUM_THREADS="1")
    started = time.monotonic()
    subprocess.run(["lean", "--version"], check=True, env=env, cwd=out)
    for i,name in enumerate(mods,1):
        print(f"[{i}/{len(mods)}] {name}", flush=True)
        cmd = ["lean", "-j1", "-M" + str(limit), "-DwarningAsError=true",
               "-o", name + ".olean", name + ".lean"]
        result = subprocess.run(cmd, cwd=out, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        if result.stdout:
            print(result.stdout, end="", flush=True)
        result.check_returncode()
        if name == "TriAudit":
            (out / "axioms.txt").write_text(result.stdout)
            for decl in AUDIT:
                if "'" + decl + "' does not depend on any axioms" in result.stdout:
                    continue
                match = re.search("'" + re.escape(decl) +
                                  r"' depends on axioms: \[([^\]]*)\]", result.stdout)
                if not match or (set(re.split(r",\s*",match[1])) -
                                 {"propext", "Classical.choice", "Quot.sound"}):
                    raise RuntimeError("unexpected axiom report: " + decl)
    print(f"verified {len(mods)} modules in {time.monotonic() - started:.1f}s", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--memory", type=int, default=1260, help="Lean allocation limit in MB")
    p.add_argument("--generate-only", action="store_true")
    args = p.parse_args()
    dest = args.out.resolve()
    names = prepare(dest)
    if not args.generate_only:
        replay(dest, names, args.memory)
