"""Emit Lean proofs against the existing two dictionaries, never fresh row data."""
import argparse
from pathlib import Path


def join(terms):
    if len(terms) == 1:
        return terms[0]
    mid = len(terms) // 2
    return f"(BlockSpan.join {join(terms[:mid])} {join(terms[mid:])})"


def emit(root, name, imports, body, ns, dictionary):
    header = "".join(f"import {module}\n" for module in imports)
    with (root / (name + ".lean")).open("x", encoding="utf-8") as out:
        out.write(header + f"""
namespace {ns}
open WidthTen {dictionary}

set_option maxHeartbeats 0
set_option maxRecDepth 100000

""" + body.strip() + f"\n\nend {ns}\n")


def generate(root, dark):
    stem, source, count, scope, child, dictionary = (
        ("FasciaDark", "MirrorDictData", 62309, "Fascia.Dark", "South", "Mirror.Verified")
        if dark else
        ("Fascia", "RosterDictData", 117907, "Fascia", "East", "WidthTen.GeneratedDict")
    )
    ns = f"LangtonsAnt.Oblique.{scope}.{child}"

    def write(name, imports, body):
        emit(root, stem + name, imports, body, ns, dictionary)

    write("Data", [stem + "Check", source], """
def raw := decodeRow width lookupTable
def claim (i : Nat) : Prop := i < size → check budget (raw i) = true
""")
    piece, group = 32, 256
    modules, blocks = [], []
    for i, lo in enumerate(range(0, count, group)):
        hi = min(lo + group, count)
        lines, parts = [], []
        for j in range(lo, hi, piece):
            size = min(piece, hi-j)
            name = f"part{j:06d}"
            lines.append(f"theorem {name} : runBlock budget size raw {j} {size} = true := by\n"
                         "  decide +kernel")
            parts.append(f"({scope}.span {name})")
        block, module = f"block{i:04d}", f"Chunk{i:04d}"
        lines.append(f"theorem {block} : BlockSpan claim {lo} {hi} :=\n  {join(parts)}")
        write(module, [stem + "Data"], "\n\n".join(lines))
        modules.append(stem + module)
        blocks.append(block)
    write("Final", modules, f"""
theorem allRows : BlockSpan claim 0 size :=
  {join(blocks)}

theorem safe : Safe budget (RowAt rows size) :=
  @{scope}.sound budget size width dictWidth lookupTable lookupValues
    (by decide +kernel) (fun i hi => allRows i (Nat.zero_le _) hi hi)

#print axioms safe
""")
    print(f"{count} rows, {len(modules)} chunks, at most {piece} rows per reduction")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    root = parser.parse_args().directory
    root.mkdir(parents=True, exist_ok=False)
    for dark in (False, True):
        generate(root, dark)
