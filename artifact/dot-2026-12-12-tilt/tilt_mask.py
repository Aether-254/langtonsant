"""Optional generator for TiltMask.lean; all facts checked by Lean.
Represent a reflected white window by all black cells in the right-turn rule.
"""
from pathlib import Path


def masks():
    start = 2**128 - 1
    stack, seen = [start], {start}
    while stack:
        b = stack.pop()
        for y in (1, 3, 5, 7):
            x, d, q = 0, 0, b
            for _ in range(85):
                if not 0 <= y <= 8:
                    break
                if x < 0:
                    if q not in seen:
                        stack.append(q)
                        seen.add(q)
                    break
                assert x < 8
                bit = 1 << (16*x + y)
                d = (d + (-1 if q & bit else 1)) % 4
                q ^= bit
                x += (1, 0, -1, 0)[d]
                y += (1, -1, -1, 1)[d]
            else:
                raise ValueError("exhausted fuel")
    assert len(seen) == 2694
    return sorted(seen)


def node(xs):
    if len(xs) <= 8:
        return ".leaf [" + ", ".join(map(hex, xs)) + "]"
    k = len(xs) // 2
    return f".fork {xs[k]:#x} (\n  {node(xs[:k])}) (\n  {node(xs[k:])})"


def generate():
    definitions = []
    proofs = []

    def group(xs, name):
        if len(xs) < 100:
            body = "\n  " + node(xs)
            proof = "by decide +kernel"
        else:
            k = len(xs) // 2
            group(xs[:k], name+"L")
            group(xs[k:], name+"R")
            body = f" .fork {xs[k]:#x} {name}L {name}R"
            proof = f"MaskTree.all_fork {xs[k]:#x} ok_{name}L ok_{name}R"
        definitions.append(f"def {name} : MaskTree :={body}\n")
        proofs.append(f"theorem ok_{name} : {name}.all valid = true :=\n  {proof}\n")

    group(masks(), "tree")
    return """import BarrierTree

/-! Mirrored eight-column barrier. Starting with all ones accounts for
the colour complement under the antidiagonal reflection. The 2694 masks
are merely witnesses for closure under every legal west launch. -/
namespace LangtonsAnt.Oblique.Tilt.Mirror
open WhiteBarrier

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

""" + "".join(definitions) + """
def valid : Nat → Bool := entryCheck 8 85 [1,3,5,7] tree

""" + "".join(proofs) + """
theorem initial : tree.has (2^128 - 1) = true := by decide +kernel

theorem safe : ∀ b, tree.has b = true → ∀ y ∈ [1,3,5,7],
    ∃ fuel, check 8 (fun a => tree.has a) fuel b 0 y .east = true := by
  intro b hb y hy
  exact ⟨85, List.all_eq_true.mp (MaskTree.of_all ok_tree hb) y hy⟩

end LangtonsAnt.Oblique.Tilt.Mirror
"""


if __name__ == "__main__":
    Path(__file__).with_name("TiltMask.lean").write_text(generate(), encoding="utf-8")
