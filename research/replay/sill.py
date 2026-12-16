"""Specialize two upstream proofs to allow overhangs near the cut.

Keep the original sources and declarations unchanged. The new Ribbon uses
the roof only for x >= X+9. A site with x <= X+8 on any of the four
observed lines y <= B-X+4 has weight <= B+12 by arithmetic alone.
No timed replay or guarded-pair lemma is copied into this namespace.
"""
from hashlib import sha256
from pathlib import Path

GATE = "e9b08a0ae1a3fc4a2a1d11d9454e6f19dc1679feea9b916e71b889f6265cab41"
PASSAGE = "fee3d7db03b4783bdb54686ca8bdee82bbe78201aada66121371588e7840be66"
END = "\nend LangtonsAnt.Twelve.Energy.Sill\n"


def prefix(name, digest, stop):
    raw = Path("/src", name + ".lean").read_bytes()
    if sha256(raw).hexdigest() != digest:
        raise ValueError(f"upstream changed: {name}")
    text = raw.decode().split(stop, 1)[0]
    start = "namespace LangtonsAnt.Twelve.Energy.Sloped"
    imports = text.split("/-!", 1)[0]
    body = text.split(start, 1)[1]
    return (imports + "/- Derived from " + name + "; see research/replay/sill.py. -/\n"
            "namespace LangtonsAnt.Twelve.Energy.Sill" + body)


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"ambiguous substitution: {old}")
    return text.replace(old, new)


def main():
    out = Path("gen-sill")
    out.mkdir()
    gate = prefix("TwelveAsymGate", GATE, "open WidthTen (Outcome)")
    gate = gate[:gate.index("theorem Ribbon.right")] + gate[gate.index("private theorem x_step"):]
    gate = once(gate, "(X ≤ (run s i).pos.1 →", "(X+9 ≤ (run s i).pos.1 →")
    gate = once(gate, "by_cases hX : X ≤", "by_cases hX : X+9 ≤")
    passage = prefix("TwelveAsymPassage", PASSAGE, "open WidthTen (pairStep)")
    passage = once(passage, "import TwelveAsymGate", "import SillGate")
    (out / "SillGate.lean").write_text(gate.rstrip() + "\n" + END)
    (out / "SillFrame.lean").write_text(passage.rstrip() + "\n" + END)


if __name__ == "__main__":
    main()
