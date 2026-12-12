#!/usr/bin/env python3
"""Generate independent Lean checker chunks from an untrusted TSV roster.

Compile RosterDataNNNN modules, then RosterData, then RosterChunkNNNN.
Only if all chunks are present, compile RosterFinal. Every acceptance
theorem uses decide +kernel, not the generator or a native proof axiom.
"""
import argparse
from pathlib import Path

NAMESPACE = "LangtonsAnt.WidthTen.GeneratedRoster"


def save(dest, mod, imports, code):
    path = dest / (mod + ".lean")
    with path.open("x", encoding="utf-8") as f:
        f.write("".join("import " + m + "\n" for m in imports))
        f.write(f"\nnamespace {NAMESPACE}\n\n")
        f.write(code)
        f.write(f"\nend {NAMESPACE}\n")


def packed_slot(values):
    width = max((v.bit_length() for v in values), default=0)
    bits = sum(v << (width * i) for i, v in enumerate(values))
    return f"⟨{width}, 0x{bits:x}⟩"


def chooser(lo, hi):
    if hi - lo == 1:
        return f"block{lo:04d}"
    mid = (lo + hi) // 2
    return f"(if j < {mid} then {chooser(lo, mid)} else {chooser(mid, hi)})"


def partition_proof(lo, hi, depth=0):
    lead = "  " * depth
    if hi - lo == 1:
        return [lead + f"have h_eq : j = {lo} := by omega",
                lead + f"rw [h_eq]",
                lead + f"exact checked{lo:04d}"]
    mid = (lo + hi) // 2
    a = partition_proof(lo, mid, depth + 1)
    b = partition_proof(mid, hi, depth + 1)
    return ([lead + f"by_cases h{depth} : j < {mid}"] +
            [lead + "· " + a[0].lstrip()] + a[1:] +
            [lead + "· " + b[0].lstrip()] + b[1:])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("tsv", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--size", type=int, default=128)
    ap.add_argument("--budget", type=int, default=217)
    ap.add_argument("--only-chunk", type=int, action="append",
                    help="emit only these proof chunks, for local benchmarking")
    args = ap.parse_args()
    assert 0 < args.size and 0 <= args.budget
    with args.tsv.open(encoding="utf-8") as f:
        rows = [tuple(map(int, s.split())) for s in f if s.strip()]
    n = len(rows)
    assert n > 0 and rows[0][0] == 0 and rows[0][1] % 2 == 1
    for r in rows:
        assert len(r) == 12 and all(x >= 0 for x in r)
        assert all(t < n for t in r[7:]), "out-of-range successor index"
    args.output.mkdir(parents=True, exist_ok=True)
    blocks = (n + args.size - 1) // args.size
    for i in range(blocks):
        block = rows[i * args.size:(i + 1) * args.size]
        code = f"def block{i:04d} : PackedBlock :=\n  ⟨"
        code += ",\n   ".join(packed_slot(c) for c in zip(*block))
        code += "⟩\n"
        save(args.output, f"RosterData{i:04d}", ["TenRosterPack"], code)
    core = f"""def width : Nat := {args.size}
def budget : Nat := {args.budget}
def size : Nat := {n}
def lookup (j : Nat) : PackedBlock :=
  if j < {blocks} then {chooser(0, blocks)} else default

def rows := decodeRow width lookup
def target := decodeTarget width lookup
"""
    save(args.output, "RosterData", [f"RosterData{i:04d}" for i in range(blocks)], core)
    selection = list(range(blocks)) if args.only_chunk is None else sorted(set(args.only_chunk))
    assert all(0 <= i < blocks for i in selection)
    for i in selection:
        proof = f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked{i:04d} : chunkCheck width size budget rows target {i} = true := by
  decide +kernel
"""
        save(args.output, f"RosterChunk{i:04d}", ["RosterData"], proof)
    if len(selection) == blocks:
        proof = "\n".join(partition_proof(0, blocks, 1))
        final = f"""theorem allChunks :
    ∀ j < (size+width-1)/width, chunkCheck width size budget rows target j = true := by
  intro j hj
  change j < {blocks} at hj
{proof}

theorem checkedRoster : Roster (RowAt rows size) :=
  roster_of_chunks (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) allChunks

#print axioms checkedRoster
"""
        save(args.output, "RosterFinal", [f"RosterChunk{i:04d}" for i in selection], final)


if __name__ == "__main__":
    main()
