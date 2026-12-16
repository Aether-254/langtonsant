#!/usr/bin/env python3
"""Rebuild selected oblique-strip certificates off line, without a checkout."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

REV = "1095ebaff1a5df743930280f94917dd046b7e4a0"
HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parent
ROOT = RESEARCH.parent
PROFILES = ("theory", "roof", "sextant", "edge", "vent", "uniform", "summit", "ridge",
            "crown", "all")


def git(*args):
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL="",
               GIT_TERMINAL_PROMPT="0")
    return subprocess.check_output(
        ["git", "--no-replace-objects", "-c", "core.fsmonitor=false", *args],
        cwd=ROOT, env=env)


def snapshot(work):
    # Use the paths in the pinned tree, not a search by possibly ambiguous stem.
    blobs = {}
    for line in git("ls-tree", "-rz", REV).split(b"\0"):
        head, _, name = line.partition(b"\t")
        if head.startswith(b"100"):
            blobs[name.decode(errors="surrogateescape")] = head.split()[2].decode()
    for line in (HERE / "upstream.txt").read_text().splitlines():
        if not re.fullmatch(r"[\w./-]+", line) or ".." in line or line not in blobs:
            raise ValueError(f"missing or invalid upstream path: {line}")
        p = Path(line)
        dst = work / "src"
        if p.suffix != ".lean":
            dst = dst / "upstream" / p.parent.name
        dst.mkdir(parents=True, exist_ok=True)
        with (dst / p.name).open("xb") as f:
            f.write(git("cat-file", "blob", blobs[line]))
    local = work / "research"
    local.mkdir()
    for pattern in ("CrownIsolation*.lean", "LinearWordTube.lean", "Ramp*.lean",
                    "Brink*.lean", "Ridge*.lean", "Fascia*.lean", "Ledge*.lean",
                    "Arc*.lean", "Cove*.lean", "Summit*.lean", "Vent*.lean",
                    "Edge*.lean", "Sextant*.lean", "sextant_rows.cpp", "vent_rows.cpp", "make_arc.py",
                    "make_brink.py", "make_fascia.py", "make_ramp.py", "ramp_rows.cpp"):
        for p in RESEARCH.glob(pattern):
            if p.is_symlink() or not p.is_file():
                raise ValueError(f"not a regular input: {p}")
            shutil.copyfile(p, local / p.name)
    driver = work / "driver"
    driver.mkdir()
    for name in ("generate.py", "sill.py", "roof.py", "sextant.py", "prove.py", "generated.sha256"):
        shutil.copyfile(HERE / name, driver / name)


def isolated(args, work, stage):
    inputs = []
    for name in ("src", "research", "driver"):
        inputs.extend(["--ro-bind", work / name, "/" + name])
    if stage == "prove":
        inputs.extend(["--ro-bind", work / "generate", "/inputs"])
    out, tmp = work / stage, work / ("tmp-" + stage)
    out.mkdir()
    tmp.mkdir()
    # No .olean, native code, cache, home or temp file produced by the
    # generator is on the verifier's Lean path or in its writable workspace.
    subprocess.run([
        "bwrap", "--unshare-all", "--die-with-parent", "--new-session",
        "--cap-drop", "ALL", "--clearenv",
        "--ro-bind", "/usr", "/usr", "--symlink", "usr/bin", "/bin",
        "--symlink", "usr/lib", "/lib", "--symlink", "usr/lib", "/lib64",
        "--ro-bind", args.lean_root.resolve(), "/lean", *inputs,
        "--bind", out, "/build", "--bind", tmp, "/tmp", "--proc", "/proc", "--dev", "/dev",
        "--setenv", "PATH", "/lean/bin:/usr/bin:/bin",
        "--setenv", "HOME", "/tmp", "--setenv", "LANG", "C.UTF-8",
        "--setenv", "LEAN_NUM_THREADS", "1", "--setenv", "LEAN_PATH", "/build",
        "--setenv", "TMPDIR", "/tmp", "--chdir", "/build",
        "python3", "-I", f"/driver/{stage}.py", args.profile, str(args.jobs),
    ], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", choices=PROFILES, nargs="?", default="summit")
    parser.add_argument("--parent", type=Path, default=ROOT / ".lake")
    parser.add_argument("--lean-root", type=Path, default=Path(os.environ.get(
        "LEAN_ROOT", Path.home() / "lean-4.36.0-linux")))
    parser.add_argument("--jobs", type=int, choices=(1, 2, 3), default=2)
    args = parser.parse_args()
    if not (args.lean_root / "bin/lean").is_file() or not shutil.which("bwrap"):
        parser.error("need bwrap and --lean-root pointing at the Lean 4.36.0 distribution")
    args.parent.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(dir=args.parent.resolve(), prefix="oblique-" + args.profile + "-"))
    print(f"WORK {work}\nUPSTREAM {REV}", flush=True)
    start = time.monotonic()
    snapshot(work)
    isolated(args, work, "generate")
    isolated(args, work, "prove")
    print(f"VERIFIED {args.profile} in {time.monotonic() - start:.1f}s; logs: {work}/prove/checks",
          flush=True)


if __name__ == "__main__":
    main()
