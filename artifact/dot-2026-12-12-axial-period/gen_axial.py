#!/usr/bin/env python3
"""Regenerate AxialTree.lean via python3 gen_axial.py > AxialTree.lean.

This program does not prove exclusions. It estimates subtree sizes to
partition the reductions into manageable leaves checked by Lean's kernel.
"""
import sys

HEADER = """import AxialScan

/-! Kernel-checked exclusions. Each leaf checks all its continuations.
The numbers at internal nodes only split the interval of next jumps. -/
namespace LangtonsAnt.AxialScan
set_option maxHeartbeats 1000000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "u " t:arg => single t
local notation "b " m:arg n:arg x:arg y:arg => splitRange m n x y
local notation "d " n:arg t:arg => descend n (by decide +kernel) t"""
LIMIT = 2000


def generate(k, m, name):
    nodes = steps = first = leaves = 0

    def split(kids, lo, hi):
        nonlocal leaves
        if sum(x[0] for x in kids[lo:hi]) <= LIMIT:
            leaves += 1
            return "l"
        if hi == lo + 1:
            assert kids[lo][1]
            return "(u " + kids[lo][1] + ")"
        mid = (hi + lo) // 2
        return f"(b {mid-lo} {hi-mid} {split(kids,lo,mid)} {split(kids,mid,hi)})"

    def scan(k, y, r, m, bits, g):
        nonlocal nodes, steps, first
        nodes += 1
        x, east, size = 0, True, 1
        while True:
            if x == g:
                if y != 64:
                    break
                if g == 8:
                    raise RuntimeError("unexpected survivor")
                first += 1
                g, r = 8, 52

            m = max(m, x)
            need = 40 - 12*m if m < 3 else g
            if x+r < need or abs(y-64) > r:
                break

            a = 1 << (128*x+y)
            y += 1 if east == bool(a & bits) else -1
            b = 1 << (128*x+y)
            if bool(a & bits) == bool(b & bits):
                east = not east
            bits ^= a ^ b
            r -= 1
            size += 1
            steps += 1
            if x == 0 and not east:
                if k == 0:
                    break
                kids = [scan(k-1, max(z,0), r-j, m, bits, g)
                        for j in range(1, r-need+1, 2) for z in (y-j, y+j)]
                size += sum(child[0] for child in kids)
                if size <= LIMIT:
                    break
                return size, f"(d {len(kids)} {split(kids,0,len(kids))})"
            x += 1 if east else -1
        return size, ""

    _, tree = scan(k, 64, 52, m, 0, 4)
    assert tree
    print(f"{name}: {nodes} launches, {steps} pairs, {first} first hits, "
          f"{leaves} leaves", file=sys.stderr)
    out = f"theorem {name} : verify {k} (root {m}) = true :=\n  "
    depth = 0
    for char in tree:
        if char == "(":
            depth += 1
            if 2 <= depth <= 9:
                out = out.rstrip() + "\n" + " " * (2*depth)
        if char == ")":
            depth -= 1
        out += char
    print(out)
    print()


if __name__ == "__main__":
    print(HEADER)
    print()
    generate(5, 3, "easy")
    generate(6, 0, "early")
    print("end LangtonsAnt.AxialScan")
    print()

