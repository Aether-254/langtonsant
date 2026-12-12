"""Regenerate WingTable.lean. The generated masks are checked in the kernel."""
from pathlib import Path


def masks(mirror):
    z = int(mirror)
    start = 2**240-1 if mirror else 0
    stack, seen = [start], {start}
    while stack:
        b = stack.pop()
        for y in range(2, 8+z, 2):
            x, d, q = 0, 0, b
            for _ in range(100):
                if not min(x, z) < y <= max(x, z)+7:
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
    assert len(seen) == (184 if mirror else 264)
    return sorted(seen)


def node(xs):
    if len(xs) <= 8:
        return ".leaf [" + ", ".join(map(hex, xs)) + "]"
    k = len(xs) // 2
    return f".fork {xs[k]:#x} (\n  {node(xs[:k])}) (\n  {node(xs[k:])})"


def table(mirror):
    tree = "south" if mirror else "east"
    o = "true" if mirror else "false"
    definitions = []
    proofs = []

    def group(xs, name):
        if len(xs) < 75:
            body = "\n  " + node(xs)
            proof = "by decide +kernel"
        else:
            k = len(xs) // 2
            group(xs[:k], name+"L")
            group(xs[k:], name+"R")
            body = f" .fork {xs[k]:#x} {name}L {name}R"
            proof = f"MaskTree.all_fork {xs[k]:#x} ok_{name}L ok_{name}R"
        definitions.append(f"def {name} : MaskTree :={body}\n")
        proofs.append(f"theorem ok_{name} : {name}.all (valid {o} {tree}) = true :=\n  {proof}\n")

    group(masks(mirror), tree)
    return "".join(definitions) + "\n" + "".join(proofs) + "\n"


def generate():
    return """import WingMachine

/-! The two closed sets of west masks, of sizes 264 and 184. -/
namespace LangtonsAnt.Oblique.Wing
open WhiteBarrier
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

""" + table(False) + table(True) + """
theorem certified (o : Bool) : ∃ good, Safe o good := by
  cases o with
  | false => exact ⟨_,safe_of_tree (by decide +kernel) ok_east⟩
  | true => exact ⟨_,safe_of_tree (by decide +kernel) ok_south⟩

end LangtonsAnt.Oblique.Wing
"""


if __name__ == "__main__":
    Path(__file__).with_name("WingTable.lean").write_text(generate(), encoding="utf-8")
