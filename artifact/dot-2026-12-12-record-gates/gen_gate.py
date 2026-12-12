#!/usr/bin/env python3
"""Regenerate the partition, not a trusted step: python3 gen_gate.py > RecordGateTree.lean."""
from __future__ import annotations

import sys

# Board entries outside this dictionary are initially white for x+y >= 0,
# arbitrary otherwise. The parent of the initial record is known white.
board = {(0, -1): 0}
directions = ((0, 1), (1, 0), (0, -1), (-1, 0))
roof = 0x38000000000000002c000000000000000800000000000000140000000
steps_seen = splits = gates = 0


def visit(x: int, y: int, d: int, t: int, r: int, steps: int):
    """Compute subtree sizes; deterministic nodes don't split the initial board."""
    global steps_seen, gates
    steps_seen += 1
    assert steps < 144
    if 35 * r + x + y <= t + 2 * r:
        return [1]
    if x + y >= 2 * r:
        assert r < 4
        return visit(x, y, d, t, r + 1, steps + 1)
    assert -30 <= x <= 30 and -30 <= y <= 30
    if r == 2 and x + y < 0 and max(x + y + 56, x + 43, y + 43) <= t:
        top = sum(1 << (64 * (u + v) + u + 31)
                  for (u, v), black in board.items() if black and u + v >= 0)
        if top == roof:
            gates += 1
            return [1]
    pos = (x, y)
    old = board.get(pos)

    def go(color: int):
        board[pos] = 1 - color
        facing = (d + 1 + 2 * color) % 4
        dx, dy = directions[facing]
        result = visit(x + dx, y + dy, facing, t + 1, r, steps + 1)
        if old is None:
            del board[pos]
        else:
            board[pos] = old
        return result

    if old is not None or x + y >= 0:
        child = go(old or 0)
        child[0] += 1
        return child
    left, right = go(0), go(1)
    return [1 + left[0] + right[0], x, y, left, right]


def render(node, depth: int = 0) -> str:
    global splits
    if node[0] <= 2500:
        return "leaf"
    splits += 1
    _, x, y, left, right = node

    def branch(child) -> str:
        term = render(child, depth + 1)
        return (" " if len(term) < 25 else "\n" + "  " * (depth + 2)) + term

    return f"(fork ({x}, {y}){branch(left)}{branch(right)})"


if __name__ == "__main__":
    tree = visit(0, 0, 0, 0, 1, 0)
    header = '''import RecordGate

/-! A partition of the unknown initial board. `fork` proves both
color choices; `leaf` discharges its entire subtree by kernel reduction.
The partition has no semantic role in the speed argument. -/
namespace LangtonsAnt.RecordFront.Gated
set_option maxHeartbeats 1000000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 8192
set_option quotPrecheck false

local notation "leaf" => valid_of_check (fuel := 144) (by decide) (by decide +kernel)
local notation "fork " p:arg x:arg y:arg => valid_split p (by unfold Box; decide) x y

theorem thirtyFive : Valid 35 4 (2^3935) 0 :=
'''
    print(header + "  " + render(tree) + "\n\nend LangtonsAnt.RecordFront.Gated\n")
    print(f"{steps_seen} states, {gates} gates, {splits + 1} leaves", file=sys.stderr)
