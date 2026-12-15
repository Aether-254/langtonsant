#!/usr/bin/env python3
"""Generate the six critical-corner split proofs. No verifier trusts Python."""
from pathlib import Path

LIMIT = 3500
STEP = (-1, -64, 1, 64)
NS = "LangtonsAnt.FinitePassage.Pulse"


def children(s):
    n, j, d, w = s
    y, x = divmod(j, 64)
    if n == 0:
        if y == 1:
            raise ValueError("unexpected surviving sketch")
        return
    u, k = divmod(n + 20, 42)
    a = u + 1
    if k <= 20:
        if not (a <= x <= a + k // 2 and a <= y and (k != 20 or y == a)):
            return
    elif not (a <= x and a + 1 <= y <= a + 1 + (k - 21) // 2 and (k != 41 or x == a)):
        return
    t = (w >> (2*j)) & 3
    if t != 1:
        e = (d + 1) % 4
        yield (n-1, j+STEP[e], e, w ^ ((t ^ 1) << (2*j)))
    if t == 1 or (t == 0 and x >= 4 and y >= 4):
        e = (d + 3) % 4
        yield (n-1, j+STEP[e], e, w ^ ((t ^ 2) << (2*j)))


class Proof:
    def __init__(self):
        self.leaves = []
        self.lines = []

    def emit(self, s, kids):
        name = f"site{len(self.lines)}"
        n, j, d, w = s
        if not kids:
            rhs = "by decide +kernel"
        else:
            link = "single" if len(kids) == 1 else "both"
            rhs = link + " " + " ".join(kids) + " (by decide +kernel)"
        self.lines.append(f"private theorem {name} : scan {n} {j} {d} {w:#x} = true := {rhs}")
        return name

    def leaf(self, s, size):
        self.leaves.append(size)
        return self.emit(s, [])

    def visit(self, s):
        kids = [(t, *self.visit(t)) for t in children(s)]
        size = 1 + sum(n for _, n, _ in kids)
        if size <= LIMIT:
            return size, None
        refs = [name or self.leaf(t, n) for t, n, name in kids]
        return size, self.emit(s, refs)

    def write(self, lag):
        s = (105, 64*(4+lag)+3, 0, 0)
        size, top = self.visit(s)
        top = top or self.leaf(s, size)
        path = Path(f"PulseLag{lag}.lean")
        with path.open("w", encoding="utf8", newline="\n") as f:
            print("import PulseLink\n", file=f)
            print(f"namespace {NS}", file=f)
            print("set_option maxHeartbeats 12000000", file=f)
            print("set_option maxRecDepth 5000", file=f)
            print(*self.lines, sep="\n", file=f)
            print(f"theorem lag{lag} : launch {lag} = true := {top}", file=f)
            print(f"end {NS}\n", file=f)
            print(f"#print axioms {NS}.lag{lag}", file=f)
        print(path.name, size, "nodes,", len(self.leaves), "leaves, max", max(self.leaves))


if __name__ == "__main__":
    for lag in range(0, 11, 2):
        Proof().write(lag)
