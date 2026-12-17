#!/usr/bin/env python3
"""Review a locally rebuilt q32 compact-beta inventory. Not a Lean proof.

Invoke AFTER a successful, trusted check-beta.sh replay, not on downloaded
objects/checkpoints. This is an integrity cross-check, not a signature or
a substitute for Lean. The build driver separately probes the external
import closure; here we check that all markers agree on each epoch.
"""
import hashlib
import json
from pathlib import Path
import re
import sys

if len(sys.argv) != 2:
    raise SystemExit("usage: python3 review.py OUTPUT/compact-beta")
tree = Path(sys.argv[1])
logs = tree / "proof-logs"


def require(cond, msg):
    if not cond:
        raise SystemExit(msg)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def family(paths, expected):
    signature = hashlib.sha256()
    for p in sorted(paths):
        name = p.relative_to(tree).as_posix()
        signature.update(f"{name} {p.stat().st_size} {sha(p)}\n".encode())
    require(signature.hexdigest() == expected, "input family fingerprint mismatch")


sources = sorted(tree.glob("Fourteen*.lean"))
blobs = sorted((tree / "data").glob("*.bin"))
require((len(sources), len(blobs)) == (350, 9940), "wrong input count")
family(sources, "15d82fbd544d24c9e86ddc8d6450738ac4b30f84f1725bfa1efe252f0e5fa041")
family([tree / "graph.json", tree / "info.json"],
       "1d71e77c50af2c01f96637bf3dd5aa21cc23bac36fa7815883e403ca55a577ba")
family(blobs, "27d33dc2edd6d61fc9b6e664ff870d27c7b87e327d0507e981c39cd5f455d862")

src = {p.stem: p.read_text(encoding="utf-8") for p in sources}
plan = json.loads((tree / "graph.json").read_text())
graph = {name for _, names in plan for name in names}
require(len(graph) == 233 and graph <= src.keys(), "wrong graph plan")
imports = {n: re.findall(r"^import +([A-Za-z0-9_]+)", s, re.M) for n, s in src.items()}
used = set()


def visit(name):
    if name in used:
        return
    used.add(name)
    for child in imports.get(name, []):
        visit(child)


visit("FourteenTableFinal")
require(src.keys() <= used, "unreachable generated source")
require(used - src.keys() == {"FourteenControlRaise", "FourteenFastPattern", "FourteenMarks",
                            "FourteenQuick", "FourteenGraph", "FourteenBinaryNat"},
        "unexpected external boundary")
end = 0
blocks = 0
for i in range(201):
    s = src[f"FourteenRows{i:04}"]
    start = end
    for a, k, b, c, n in re.findall(
            r"^private theorem block(\d+) : Range shard(\d+)\.compact (\d+) (\d+)"
            r" := Range\.of_span \(n := (\d+)\) \(by decide \+kernel\)$", s, re.M):
        require(int(k) == i and int(a) == int(b) == end and 1 <= int(n) <= 64
                and int(c) == end + int(n), "row gap/overlap")
        end = int(c)
        blocks += 1
    require(start < end and f"theorem section{i:04} : Covered graph {start} {end} :=" in s,
            "section boundary mismatch")
require((blocks, end) == (102223, 6542233), "row coverage mismatch")

compiler = set()
epochs = {"graph": set(), "support": set()}
reported = []
read = []
products = {n: sha(tree / (n + ".olean")) for n in src}
for n, s in src.items():
    stamp = json.loads((logs / (n + ".json")).read_text())
    compiler.add(stamp["compiler"])
    key = "graph" if n in graph else "support"
    epochs[key].add(stamp["epoch"])
    require(stamp["sha256"] == sha(tree / (n + ".lean")) and
            stamp["result"] == products[n], f"{n}: source/object marker mismatch")
    deps = [(k + ".lean", products[k]) for k in imports[n] if k in src]
    for blob in re.findall(r'natLE% +"([^"]+)"', s):
        deps.append((blob, sha(tree / blob)))
        read.append(blob)
    encoded = json.dumps(deps, separators=(",", ":")).encode()
    require(stamp["imports"] == hashlib.sha256(encoded).hexdigest(),
            f"{n}: internal import or literal mismatch")
    lines = (logs / (n + ".txt")).read_text().splitlines()
    require(len(lines) == s.count("#print axioms"), f"{n}: missing or extra audit lines")
    for line in lines:
        require(re.fullmatch(r"'.+' depends on axioms: \[(?:propext|Classical\.choice|Quot\.sound)"
                             r"(?:, (?:propext|Classical\.choice|Quot\.sound))*\]", line),
                f"{n}: unexpected audit line {line!r}")
        reported.append(line)
require(len(compiler) == 1 and "version 4.36.0," in next(iter(compiler)), "compiler mismatch")
for group in epochs.values():
    require(len(group) == 1 and re.fullmatch("[0-9a-f]{64}", next(iter(group))), "epoch mismatch")
require(len(reported) == 338, "audit count mismatch")
require(sorted(read) == [p.relative_to(tree).as_posix() for p in blobs], "literal use mismatch")
for name in ("all_rows", "control32", "control43"):
    require(any(line.startswith(f"'LangtonsAnt.Fourteen.Table.Witness.{name}' ")
                for line in reported), f"missing {name}")
print("350 generated modules: 117 support + 233 graph; 9940 consumed literals")
print("201 row sections, 102223 consecutive blocks; rows [0, 6542233)")
print("338 standard-axiom reports; marker hashes and internal dependency hashes match")
print(next(iter(compiler)))
for key, group in epochs.items():
    print(key, "epoch", next(iter(group)))
print("audit-list SHA-256:", hashlib.sha256(("\n".join(reported) + "\n").encode()).hexdigest())
print((logs / "FourteenTableFinal.txt").read_text().strip())
