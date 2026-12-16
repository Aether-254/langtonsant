#!/usr/bin/env python3
"""Pack untrusted ramp_rows TSVs and emit a disjoint cover by kernel checks."""
import argparse
from pathlib import Path

BLOCK, SLOT, GROUP = 128, 32, 32
CHUNK, PIECE = 256, 32
BUDGET = 200


def pack(xs):
    width = max(x.bit_length() for x in xs)
    bits = sum(x << (i * width) for i, x in enumerate(xs))
    return f"⟨{width}, 0x{bits:x}⟩"


def balanced(lo, hi, leaf, join):
    if hi == lo + 1:
        return leaf(lo)
    m = (lo + hi) // 2
    return join(m, balanced(lo, m, leaf, join), balanced(m, hi, leaf, join))


def select(mid, left, right):
    return f"(bif Nat.blt j {mid} then {left} else {right})"


def glue(names):
    return balanced(0, len(names), names.__getitem__, lambda _, l, r: f"(BlockSpan.join {l} {r})")


def load(path):
    rows = []
    ids = {0: 0}
    with path.open(encoding="ascii") as source:
        for line in source:
            r = tuple(int(x, 16) for x in line.split())
            if len(r) != 12 or min(r) < 0:
                raise ValueError(f"invalid row {len(rows)}")
            lanes = [ids.setdefault(x, len(ids)) for x in r[1:7]]
            rows.append((r[0], *lanes, *r[7:]))
    n = len(rows)
    if not rows or rows[0][0] != 0 or any(max(r[7:]) >= n for r in rows):
        raise ValueError("empty, missing initial suffix, or target outside roster")
    values = sorted(ids)
    remap = {ids[v]: i for i, v in enumerate(values)}
    return values, [(r[0], *(remap[i] for i in r[1:7]), *r[7:]) for r in rows]


class Writer:
    def __init__(self, output, side, profile=None):
        self.dir = output
        self.side = side
        self.profile = profile or side
        self.prefix = "Ramp" + side.capitalize()
        self.ns = "LangtonsAnt.Oblique.Ramp." + side.capitalize()

    def emit(self, suffix, imports, body):
        name = self.prefix + suffix
        with (self.dir / f"{name}.lean").open("x", encoding="utf-8") as out:
            out.writelines(f"import {dep}\n" for dep in imports)
            out.write(f"\nnamespace {self.ns}\nopen LangtonsAnt.WidthTen\n")
            out.write("set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n")
            out.write(body + f"\nend {self.ns}\n")
        return name

    def blocks(self, stem, ty, data, width, make):
        mods = []
        count = (len(data) + width - 1) // width
        for g, lo in enumerate(range(0, count, GROUP)):
            hi = min(count, lo + GROUP)
            defs = []
            for j in range(lo, hi):
                obj = make(data[j*width:(j+1)*width])
                defs.append(f"def {stem}{j} : {ty} := {obj}\n")
            choice = balanced(lo, hi, lambda j: f"{stem}{j}", select)
            arg = "j" if lo + 1 < hi else "_j"
            defs.append(f"def {stem}Group{g} ({arg} : Nat) : {ty} := {choice}\n")
            mods.append(self.emit(f"{stem}{g:04d}", ["RampCheck"], "\n".join(defs)))
        lookup = balanced(0, len(mods), lambda g: f"{stem}Group{g} j",
                          lambda m, l, r: select(GROUP*m, l, r))
        return mods, f"def read{stem} (j : Nat) : {ty} := {lookup}\n"

    def generate(self, source):
        values, rows = load(source)
        n = len(rows)
        vmods, vlookup = self.blocks("Values", "Slot", values, SLOT, pack)
        def table(block):
            return "⟨" + ",\n    ".join(pack(col) for col in zip(*block)) + "⟩"
        tmods, tlookup = self.blocks("Blocks", "PackedBlock", rows, BLOCK, table)
        data = self.emit("Data", vmods + tmods, f"""{vlookup}
{tlookup}
def size : Nat := {n}
def rows := decodeDictRow {BLOCK} {SLOT} readBlocks readValues
def target := decodeTarget {BLOCK} readBlocks
def test := checkRow {self.profile} size {BUDGET} rows target
def goal (i : Nat) : Prop := test i = true
""")
        chunks, proofs = [], []
        for j, lo in enumerate(range(0, n, CHUNK)):
            hi = min(n, lo + CHUNK)
            parts, defs = [], []
            for start in range(lo, hi, PIECE):
                length = min(PIECE, hi - start)
                name = f"piece{start}"
                defs.append(f"theorem {name} : checkRange test {start} {length} = true := by\n"
                            "  decide +kernel\n")
                parts.append(f"(span {name})")
            defs.append(f"theorem checked{j} : BlockSpan goal {lo} {hi} :=\n  {glue(parts)}\n")
            chunks.append(self.emit(f"Chunk{j:04d}", [data], "\n".join(defs)))
            proofs.append(f"checked{j}")
        self.emit("Final", chunks, f"""theorem cover : BlockSpan goal 0 size :=
  {glue(proofs)}

theorem checked : Table {self.profile} (RowAt rows size) :=
  @certify {self.profile} size {BUDGET} rows target
    (by decide) (by decide +kernel) (by decide +kernel) cover

#print axioms checked
""")
        print(f"{self.prefix}: rows={n} values={len(values)} groups={len(vmods)+len(tmods)} "
              f"chunks={len(chunks)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--west", type=Path, help="white, short lip (4,10)")
    parser.add_argument("--south", type=Path, help="reflected black (4,10)")
    parser.add_argument("--east", type=Path, help="optional white reference (5,9)")
    args = parser.parse_args()
    if not (args.east or args.south or args.west):
        parser.error("supply at least one input table")
    args.output.mkdir(parents=True, exist_ok=False)
    for side in ("east", "south", "west"):
        source = getattr(args, side)
        if source:
            profile = "⟨false, 4, 10⟩" if side == "west" else side
            Writer(args.output, side, profile).generate(source)
