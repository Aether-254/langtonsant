#!/usr/bin/env python3
"""Generate auxiliary, kernel-checked fresh record proofs on existing data."""
from pathlib import Path
import argparse


def write(directory, stem, deps, kind, imported, body):
    path = directory / (stem + ".lean")
    with path.open('x', encoding='utf-8') as out:
        for dep in deps:
            out.write("import " + dep + "\n")
        ns = "LangtonsAnt.Oblique.Record." + kind
        out.write(f"""
namespace {ns}
open WidthTen {imported}

set_option maxRecDepth 100000
set_option maxHeartbeats 0

{body.strip()}

end {ns}
""")


def joined(names):
    if len(names) == 1:
        return names[0]
    j = len(names) // 2
    return f"(BlockSpan.join {joined(names[:j])} {joined(names[j:])})"


def generate(directory, piece=32, group=8):
    rows = 117907
    kind, imported, dep = "East", "WidthTen.GeneratedDict", "RosterDictData"
    stem = "Record" + kind
    header = f"""def raw := decodeRow width lookupTable
def claim (i : Nat) : Prop := i < size → check budget (raw i) = true"""
    write(directory, stem + "Data", ["RecordCheck", dep], kind, imported, header)
    count = (rows+piece*group-1)//(piece*group)
    mods, proofs = [], []
    for g in range(count):
        lo, hi = g*piece*group, min((g+1)*piece*group, rows)
        lines, terms = [], []
        for x in range(lo, hi, piece):
            n = min(piece, hi-x)
            q = f"piece{x:06d}"
            lines.append(f"""theorem {q} : runBlock budget size raw {x} {n} = true := by
  decide +kernel""")
            terms.append(f"(Record.span {q})")
        p = f"proof{g:04d}"
        lines.append(f"theorem {p} : BlockSpan claim {lo} {hi} :=\n  {joined(terms)}")
        mod = stem + f"Chunk{g:04d}"
        write(directory, mod, [stem + "Data"], kind, imported, "\n\n".join(lines))
        mods.append(mod)
        proofs.append(p)
    end = f"""theorem allRows : BlockSpan claim 0 size :=
  {joined(proofs)}

theorem safe : Safe budget (RowAt rows size) :=
  @Record.sound budget size width dictWidth lookupTable lookupValues
    (by decide +kernel) (fun i hi => allRows i (Nat.zero_le _) hi hi)

#print axioms safe"""
    write(directory, stem + "Final", mods, kind, imported, end)
    print(f"{kind}: {rows} rows, {count} modules, {piece} rows per kernel reduction")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("directory", type=Path)
    args = ap.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    generate(args.directory)


if __name__ == "__main__":
    main()
