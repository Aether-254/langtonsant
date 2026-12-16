"""Run only in run.py's fresh verification sandbox. No generator imports."""
from collections import deque
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
import hashlib
from pathlib import Path
import re
import subprocess
import sys
import time

TARGETS = {
    "theory": ("RidgeBounds", "LedgePrice", "SummitBounds", "VentBounds",
               "VentScale", "EdgeSlots", "EdgeGap", "SextantCentre", "SextantPackets"),
    "roof": ("EdgeChecked",),
    "sextant": ("SextantCentre", "Hex15Final"),
    "edge": ("EdgeCertified",),
    "uniform": ("VentAudit", "EdgeChecked", "EdgeAudit"),
    "vent": ("VentAudit",),
    "summit": ("SummitAudit",),
    "ridge": ("RidgeAudit",),
    "crown": ("CrownAudit", "CrownIsolationTube"),
    "all": ("CrownAudit", "CrownIsolationTube", "FasciaAudit", "BrinkFascia",
            "RampEastFinal", "RidgeAudit", "LedgeCertified", "SummitAudit", "VentAudit",
            "EdgeChecked", "EdgeAudit", "SextantCentre", "Hex15Final"),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
LOGS = Path("checks")


def generated(profile):
    dirs = {"tilt": [Path("/inputs/TiltMask.lean")]}
    if profile in ("theory", "edge", "uniform", "vent", "summit", "all"):
        dirs["gen-sill"] = Path("/inputs/gen-sill").glob("*.lean")
    if profile in ("roof", "edge", "uniform", "all"):
        dirs["gen-roof"] = Path("/inputs/gen-roof").glob("*.lean")
    if profile in ("sextant", "all"):
        dirs["Hex15"] = Path("/inputs/gen-sextant").glob("Hex15*.lean")
    if profile in ("edge", "uniform", "vent", "summit", "all"):
        dirs["Arc"] = Path("/inputs/gen-arc").glob("Arc*.lean")
    if profile in ("summit", "all"):
        dirs["Cove"] = Path("/inputs/gen-arc").glob("Cove*.lean")
    if profile in ("uniform", "vent", "all"):
        dirs["Vent"] = Path("/inputs/gen-arc").glob("Vent*.lean")
    if profile in ("crown", "all"):
        for kind in ("caps", "record", "wall", "twelve", "energy", "roster", "mirror"):
            name = "gen-" + kind
            dirs[name] = Path("/inputs", name).glob("*.lean")
    if profile in ("ridge", "all"):
        dirs["gen-brink"] = Path("/inputs/gen-brink").glob("*.lean")
    if profile in ("uniform", "vent", "ridge", "all"):
        sides = ["RampSouth"] if profile in ("uniform", "vent") else ["RampWest", "RampSouth"]
        if profile == "all":
            sides.append("RampEast")
        for side in sides:
            dirs[side] = Path("/inputs/gen-ramp").glob(side + "*.lean")
    if profile == "all":
        dirs["gen-fascia-both"] = Path("/inputs/gen-fascia-both").glob("*.lean")
        dirs["gen-ledge"] = Path("/inputs/gen-ledge").glob("*.lean")
    expected = {}
    for line in Path("/driver/generated.sha256").read_text().splitlines():
        kind, n, sha = line.split()
        expected[kind] = int(n), sha
    for kind, paths in dirs.items():
        dig = hashlib.sha256()
        paths = sorted(paths, key=lambda p: p.name)
        for p in paths:
            if p.parent.is_symlink() or p.is_symlink() or not p.is_file():
                raise ValueError(f"not a regular file: {p}")
            dig.update(p.name.encode() + b"\0" + hashlib.sha256(p.read_bytes()).digest())
        if (len(paths), dig.hexdigest()) != expected[kind]:
            raise ValueError(f"{kind}: source set changed: {len(paths)} {dig.hexdigest()}")
        print("PINNED", kind, len(paths), dig.hexdigest(), flush=True)
        yield from paths


def resolve(profile):
    modules = {}
    for paths in (Path("/src").glob("*.lean"), Path("/research").glob("*.lean"),
                  generated(profile)):
        for p in paths:
            if p.stem in modules or not re.fullmatch(r"[A-Za-z]\w*", p.stem):
                raise ValueError(f"duplicate or invalid module {p}")
            modules[p.stem] = p
    edges = {}
    manifest = []

    def visit(m):
        if m in edges or m.partition(".")[0] in {"Init", "Lean", "Std", "Lake"}:
            return
        source = modules[m].read_bytes()
        imports = re.findall(rb"^(?:public |meta |private )*import +([\w.]+)", source, re.M)
        edges[m] = []
        for name in imports:
            key = name.decode()
            visit(key)
            if key in edges:
                edges[m].append(key)
        p = Path(m + ".lean")
        with p.open("xb") as f:
            f.write(source)
        manifest.append(f"{hashlib.sha256(source).hexdigest()}  {p}\n")

    for root in TARGETS[profile]:
        visit(root)
    Path("sources.sha256").write_text("".join(sorted(manifest)))
    return edges


def check(name):
    start = time.monotonic()
    dst = name + ".olean"
    log = LOGS / (name + ".log")
    # BlankHighway is an upstream standalone proof, not a PeriodicWords cell.
    memory = 3584 if name == "BlankHighway" else 1536
    with log.open("xb") as f:
        run = subprocess.run(["lean", "-j1", f"-M{memory}", "-DwarningAsError=true",
                              "-o", dst, name + ".lean"], stdout=f, stderr=subprocess.STDOUT)
    data = log.read_text()
    if run.returncode or not Path(dst).is_file() or "sorryAx" in data or "ofReduceBool" in data:
        raise RuntimeError(f"{name} exit={run.returncode}\n{data[-3000:]}")
    for block in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", data):
        extra = {a.strip() for a in block.split(",")} - ALLOWED
        if extra:
            raise ValueError(f"{name}: unexpected axioms: {extra}")
    return time.monotonic() - start


def prove(profile, jobs):
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    if not re.search(r"version 4\.36\.0[, )]", version):
        raise ValueError("use Lean 4.36.0")
    LOGS.mkdir()
    edges = resolve(profile)
    print("TARGETS", *TARGETS[profile], "modules", len(edges), flush=True)
    graph = TopologicalSorter(edges)
    graph.prepare()
    ready, pending = deque(), {}
    n = 0
    with ThreadPoolExecutor(jobs) as pool, Path("timeline").open("x") as f:
        while graph.is_active():
            ready.extend(graph.get_ready())
            while ready and len(pending) < jobs:
                name = ready.popleft()
                pending[pool.submit(check, name)] = name
            done, _ = wait(pending, return_when=FIRST_COMPLETED)
            for task in done:
                elapsed = task.result()
                name = pending.pop(task)
                graph.done(name)
                n += 1
                line = f"{n}/{len(edges)} {name} {elapsed:.2f}"
                print(line, file=f, flush=True)
                if n % 100 == 0 or name in TARGETS[profile] or name.endswith("Final"):
                    print(line, flush=True)
    for name in TARGETS[profile]:
        audit = (LOGS / (name + ".log")).read_text()
        count = len(re.findall(r"^#print axioms ", Path(name + ".lean").read_text(), re.M))
        if count == 0 or count != audit.count("depends on axioms:") + audit.count("does not depend"):
            raise ValueError(f"{name}: expected {count} axiom reports")
        print(audit, end="")
        if name == "CrownAudit":
            original = Path("/src/upstream/dot-2026-12-12-crown/axioms.txt")
            if audit != original.read_text():
                raise ValueError("upstream Crown audit changed")
    print("COMPLETE", n, profile, flush=True)


if __name__ == "__main__":
    prove(sys.argv[1], int(sys.argv[2]))
