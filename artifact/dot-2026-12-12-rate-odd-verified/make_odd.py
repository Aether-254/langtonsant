#!/usr/bin/env python3
"""Generate split kernel proofs for the six odd heights. No Python trust."""
from pathlib import Path

Q = 23
LEAF = 3000
SHARD = 62000
LAGS = tuple(range(1, 12, 2))
STEP = (-1, -64, 1, 64)
NS = "LangtonsAnt.FinitePassage.Pulse.Odd"


def children(s):
    n, j, d, w = s
    y, x = divmod(j, 64)
    if n == 0:
        if y == 1:
            raise ValueError("unexpected surviving sketch")
        return
    # Stages 4,2,0 head south and stages 3,1 east; k ticks
    # remain within this stage including the present departure.
    u, rem = divmod(n - 1, Q)
    k, a = rem + 1, 1 + (u + 1) // 2
    if u % 2:
        if not (a <= x <= a + rem // 2 and a <= y and (k != Q or y == a)):
            return
    elif not (a <= x and a + 1 <= y <= a + 1 + rem // 2 and (k != Q or x == a)):
        return
    t = (w >> (2*j)) & 3
    if t != 1:
        e = (d + 1) % 4
        yield n-1, j+STEP[e], e, w ^ ((t ^ 1) << (2*j))
    if t == 1 or (t == 0 and x >= 4 and y >= 4):
        e = (d + 3) % 4
        yield n-1, j+STEP[e], e, w ^ ((t ^ 2) << (2*j))


class Proof:
    def __init__(self, lag):
        self.lag = lag
        self.cards = []
        self.running = 0
        self.splits = [([], 0)]

    def emit(self, s, kids, weight):
        idx = len(self.cards)
        name = f"q23visit{self.lag}_{idx}"
        n, j, d, w = s
        if kids:
            link = "single" if len(kids) == 1 else "both"
            rhs = link + " " + " ".join(kids) + " (by decide +kernel)"
        else:
            rhs = "by decide +kernel"
        line = f"theorem {name} : scan 23 {n} {j} {d} {w:#x} = true := {rhs}"
        if self.running + weight > SHARD:
            self.splits.append(([], 0))
            self.running = 0
        self.running += weight
        lines, total = self.splits[-1]
        lines.append(line)
        self.splits[-1] = (lines, total + weight)
        self.cards.append(name)
        return name

    def visit(self, s):
        kids = [(t, *self.visit(t)) for t in children(s)]
        size = 1 + sum(n for _, n, _ in kids)
        if size <= LEAF:
            return size, None
        refs = [name or self.emit(t, [], weight) for t, weight, name in kids]
        return size, self.emit(s, refs, 1)

    def write(self, order, costs):
        s = (5*Q, 64*(4+self.lag)+3, 0, 0)
        size, top = self.visit(s)
        top = top or self.emit(s, [], size)
        if sum(w for _, w in self.splits) != size:
            raise ValueError("lost subtree")
        prev = "OddLink"
        for i, (lines, load) in enumerate(self.splits):
            m = f"OddLag{self.lag}Part{i}"
            order.append(m)
            costs.append(f"{m} {load}")
            with Path(m+".lean").open("w", encoding="utf8", newline="\n") as f:
                print(f"import {prev}\n", file=f)
                print(f"namespace {NS}", file=f)
                print("set_option maxHeartbeats 12000000", file=f)
                print("set_option maxRecDepth 5000", file=f)
                print(*lines, sep="\n", file=f)
                if i + 1 == len(self.splits):
                    print(f"theorem q23lag{self.lag} : launch 23 {self.lag} = true := {top}", file=f)
                print(f"end {NS}", file=f)
            prev = m
        print("lag", self.lag, "nodes", size, "cards", len(self.cards), "shards", len(self.splits))
        return prev


def write(m, lines):
    Path(m).write_text("\n".join(lines)+"\n", encoding="utf8", newline="\n")


if __name__ == "__main__":
    order, costs = [], []
    tails = [Proof(lag).write(order, costs) for lag in LAGS]
    write("OddChecked.lean", [
        "import OddTwentyThree",
        *(f"import {m}" for m in tails),
        "",
        f"namespace {NS}",
        "theorem checked23 : Six :=",
        "  ⟨q23lag1,q23lag3,q23lag5,q23lag7,q23lag9,q23lag11⟩",
        f"end {NS}",
        "",
        f"#print axioms {NS}.checked23",
    ])
    write("modules.txt", order + ["OddChecked"])
    write("cost.txt", costs + ["OddChecked 0"])
