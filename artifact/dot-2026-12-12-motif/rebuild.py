#!/usr/bin/env python3
"""Reconstruct and compare the two candidate tables without third-party packages.

Not part of the proof. Lean separately checks the trie from its root, validates
any omitted branch by physical first return and checks all local inequalities.
The search choices here affect certificate discovery only.
"""
from pathlib import Path
import re

# Chronological signs. Plus means increasing depth relative to the chosen wall.
motifs = """
---+++ --++-- -+--+- -++--+ +-++-+ ++--++ +++---
----++-+++ ---+--++++ -+++--+--+ ++-++---++
----+--+++-+++ ----++-+--++++ ---+---++-++++
""".split()

# Standard longest-suffix automaton, retaining the final sign.
states = sorted({w[:i] for w in motifs for i in range(1, len(w))},
                key=lambda w: (len(w), w))
edges = []
for i, s in enumerate(states):
    for v in "-+":
        nxt = s + v
        if any(nxt.endswith(w) for w in motifs):
            continue
        while nxt not in states:
            nxt = nxt[1:]
        edges.append((i, states.index(nxt), s[-1], v))

# Propose potentials by shortest paths to the unrestricted interior through
# a truncated strip. Only the first seven columns become certificate data.
dmin, dmax = -5, 26
a = [1, 3, 5, 7, 13]
while len(a) <= dmax:
    a.append(3 * a[-2] + 2 * a[-5])
p = {d: [0 if d == dmin else 10**17] * len(states)
     for d in range(dmin, dmax + 1)}
for iteration in range(300):
    changed = False
    for d in p:
        for i, j, u, v in edges:
            dest = d - (1 if v == "+" else -1)
            if dest > dmax:
                continue
            value = 0 if dest < dmin else p[dest][j]
            if d >= 0:
                value += a[d] if u != v else -a[d]
                value -= int(d == 0 and v == "+")
            if value < p[d][i]:
                p[d][i] = value
                changed = True
    if not changed:
        break
else:
    raise ValueError("potential discovery did not stabilize")

rows = [tuple(p[d][i] for d in range(14)) for i in range(len(states))]
unique = sorted(set(rows))
tags = {w[::-1]: unique.index(row) for w, row in zip(states, rows)}
links = {(unique.index(rows[i]), unique.index(rows[j]), u, v)
         for i, j, u, v in edges}


def trie(pre="", tag=None):
    """Produce a Lean constructor token sequence, newest bit first."""
    tag = tags.get(pre, tag)
    if any(len(w) > len(pre) and w.startswith(pre) for w in tags):
        return [".fork"] + trie(pre + "-", tag) + trie(pre + "+", tag)
    return [".leaf", str(tag)]


root = Path(__file__).resolve().parent
source = (root / "MotifPotential.lean").read_text()
seed_rows = re.findall(r"  \| (\d+), k => \[([0-9, \-]+)\]\[k\]", source)
assert [int(i) for i, _ in seed_rows] == list(range(len(unique)))
assert [tuple(map(int, s.split(","))) for _, s in seed_rows] == [r[:7] for r in unique]
table = (root / "MotifTable.lean").read_text().split("def table : Trie :=")[1]
table = table.split("theorem table_height")[0]
assert re.findall(r"\.fork|\.leaf|\d+", table) == trie()
print(f"matched: {len(states)} suffixes, {len(unique)} potentials, {len(links)} transitions")
