#!/usr/bin/env python3
"""Build a kernel-only dictionary-compressed width-ten row certificate.

The generator is untrusted; no assertion here is a Lean proof. Each output
chunk is checked by reduction. RosterDictFinal is emitted only for an
exhaustive set of chunks. Existing generated sources are never overwritten.

Compile in this order: RosterDictValues*, RosterDictTable*, RosterDictData,
RosterDictChunk*, RosterDictFinal. The underlying TSV is the optional
decimal output of TenRosterSearch.lean, with whitespace-separated fields.
"""
import argparse
from pathlib import Path

NS = "LangtonsAnt.WidthTen.GeneratedDict"


def emit(out, name, deps, body):
    with (out / (name + ".lean")).open("x", encoding="utf-8") as stream:
        stream.writelines(f"import {mod}\n" for mod in deps)
        stream.write(f"\nnamespace {NS}\n\n")
        stream.write("set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n")
        stream.write(body + f"\nend {NS}\n")


def pack(xs):
    w = max(x.bit_length() for x in xs)
    b = sum(x << (w * i) for i, x in enumerate(xs))
    return f"⟨{w}, 0x{b:x}⟩"


def tree(lo, hi, name):
    if hi == lo + 1:
        return name(lo)
    mid = (lo + hi) // 2
    return f"(bif Nat.blt j {mid} then {tree(lo,mid,name)} else {tree(mid,hi,name)})"


def adjacent(lo, hi):
    if hi == lo + 1:
        return f"(BlockSpan.one (p := obligation) (j := {lo}) proof{lo:05d})"
    mid = (lo + hi) // 2
    return f"(BlockSpan.join {adjacent(lo,mid)} {adjacent(mid,hi)})"


def certify(width, j, depth):
    """Join a balanced tree of smaller proofs in one compilation unit."""
    theorems = []
    def go(w, i, levels):
        if levels == 0:
            name = f"piece{j:05d}_{len(theorems):03d}"
            theorems.append(f"theorem {name} : chunkCheck {w} size budget rows target {i} = true := by\n  decide +kernel\n")
            return name
        left = go(w//2,2*i,levels-1)
        right = go(w//2,2*i+1,levels-1)
        return f"(chunkCheck_join (w := {w//2}) (j := {i}) {left} {right})"
    proof = go(width,j,depth)
    theorems.append(f"theorem proof{j:05d} : obligation {j} :=\n  {proof}\n")
    return "\n".join(theorems)


def blocks(out, xs, width, group_size, stem, ty, build):
    deps, count = [], (len(xs)+width-1)//width
    for g, lo in enumerate(range(0, count, group_size)):
        hi = min(count, lo + group_size)
        mod = f"RosterDict{stem}{g:04d}"
        defs = []
        for i in range(lo, hi):
            obj = build(xs[i*width:(i+1)*width])
            defs.append(f"def v{stem}{i:05d} : {ty} := {obj}\n")
        choice = tree(lo, hi, lambda i: f"v{stem}{i:05d}")
        var = "j" if hi > lo+1 else "_j"
        defs.append(f"def read{stem}{g:04d} ({var} : Nat) : {ty} := {choice}\n")
        emit(out, mod, ["TenRosterDict"], "\n".join(defs))
        deps.append(mod)
    # Group selectors compare a group index. Each selected group then
    # compares its original absolute block numbers.
    def select(a,b):
        if b-a == 1:
            return f"read{stem}{a:04d} j"
        m = (a+b)//2
        return f"(bif Nat.blt j {m*group_size} then {select(a,m)} else {select(m,b)})"
    top = select(0,len(deps))
    return deps, f"def lookup{stem} (j : Nat) : {ty} := {top}\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("tsv", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--size", type=int, default=128, help="rows per checked chunk")
    ap.add_argument("--split", type=int, default=2, help="halve each kernel computation this many times")
    ap.add_argument("--dict-size", type=int, default=32, help="lane values per slot")
    ap.add_argument("--group-size", type=int, default=32, help="slots per Lean module")
    ap.add_argument("--budget", type=int, default=217, help="paired replay budget")
    ap.add_argument("--only-chunk", type=int, action="append",
                    help="generate selected proof chunks for benchmarking")
    args = ap.parse_args()
    w,d,g,k = args.size,args.dict_size,args.group_size,args.budget
    if min(w,d,g) <= 0 or k < 0:
        ap.error("positive sizes and nonnegative budget required")
    if args.split < 0 or args.split >= w.bit_length() or w % (1<<args.split):
        ap.error("chunk size must be divisible by 2**split")
    rows = []
    ids = {0:0}
    with args.tsv.open(encoding="utf-8") as stream:
        for line in stream:
            if not line.strip():
                continue
            r = tuple(map(int,line.split()))
            if len(r)!=12 or min(r)<0:
                ap.error(f"invalid row {len(rows)}")
            lanes = tuple(ids.setdefault(x,len(ids)) for x in r[1:7])
            rows.append((r[0],*lanes,*r[7:]))
    n = len(rows)
    if not n or rows[0][0] != 0 or any(max(r[7:]) >= n for r in rows):
        ap.error("empty roster, missing initial suffix, or invalid target index")
    count = (n+w-1)//w
    selected = (list(range(count)) if args.only_chunk is None else sorted(set(args.only_chunk)))
    if any(j<0 or j>=count for j in selected):
        ap.error("chunk number out of bounds")
    values = sorted(ids)
    remap = {ids[v]:i for i,v in enumerate(values)}
    rows = [(r[0], *(remap[i] for i in r[1:7]), *r[7:]) for r in rows]
    out = args.output
    out.mkdir(parents=True, exist_ok=True)
    valdeps, getval = blocks(out, values, d, g, "Values", "Slot", pack)
    maketable = lambda block: "⟨" + ",\n    ".join(pack(c) for c in zip(*block)) + "⟩"
    tabledeps, gettable = blocks(out, rows, w, g, "Table", "PackedBlock", maketable)
    data = f"""def width : Nat := {w}
def dictWidth : Nat := {d}
def size : Nat := {n}
def budget : Nat := {k}
{getval}
{gettable}
def rows := decodeDictRow width dictWidth lookupTable lookupValues
def target := decodeTarget width lookupTable
def obligation (i : Nat) : Prop := chunkCheck width size budget rows target i = true
"""
    emit(out, "RosterDictData", valdeps + tabledeps, data)
    proofmods = []
    for j in selected:
        mod = f"RosterDictChunk{j:05d}"
        proof = certify(w, j, args.split)
        emit(out, mod, ["RosterDictData", "TenRosterSplit"], proof)
        proofmods.append(mod)
    if len(selected)==count:
        final = f"""theorem allRanges : BlockSpan obligation 0 {count} :=
  {adjacent(0,count)}

theorem allChunks : ∀ j < (size+width-1)/width, chunkCheck width size budget rows target j = true :=
  fun j hj => allRanges j (Nat.zero_le _) hj

theorem checkedRoster : Roster (RowAt rows size) :=
  @roster_of_dictionary width dictWidth size budget lookupTable lookupValues (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) allChunks

theorem widthTen_standard {{s : State}} (hf : FiniteSupport s.board) (B : Int) (N : Nat)
    (hs : ∀ j, N ≤ j → B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+10) :
    ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v :=
  eventual_standard_of_roster checkedRoster hf B N hs

#print axioms checkedRoster
#print axioms widthTen_standard
"""
        emit(out, "RosterDictFinal", proofmods, final)
    print(f"rows={n} dictionary={len(values)} dataModules={len(valdeps)+len(tabledeps)} "
          f"proofChunks={len(selected)}/{count} bytes={sum(p.stat().st_size for p in out.glob('*.lean'))}")


if __name__ == "__main__":
    main()

