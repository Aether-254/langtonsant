"""Standalone plain-ant verifier & negative control for five_472186.txt.xz (Python 3 stdlib only)."""
import lzma
import math
import sys
import time
from pathlib import Path

DIR = ((0, 1), (1, 0), (0, -1), (-1, 0))  # 0=N, 1=E, 2=S, 3=W


def load_board(path):
    p = Path(path)
    raw = lzma.decompress(p.read_bytes()).decode("ascii") if p.suffix == ".xz" else p.read_text("ascii")
    lines = [l.strip() for l in raw.splitlines() if l.strip()]
    n = int(lines[0])
    pts = [tuple(map(int, l.split())) for l in lines[1:]]
    assert len(pts) == n and len(set(pts)) == n, f"bad count/dups: {len(pts)} vs {n}"
    return pts


def verify(pts, n_gens=4, gen0_steps=495300, center=(-2314.5, -2419.5)):
    cx, cy = center
    b = set(pts)
    n0 = len(b)
    x, y, h = 0, 0, 1  # (0, 0) facing east
    prev_ang = math.atan2(y - cy, x - cx)
    total_ang = 0.0
    total_steps = 0
    for gen in range(1, n_gens + 1):
        L = gen0_steps + 640 * (gen - 1)
        for _ in range(L):
            z = (x, y)
            if z in b:
                b.remove(z)
                h = (h - 1) & 3
            else:
                b.add(z)
                h = (h + 1) & 3
            x += DIR[h][0]
            y += DIR[h][1]
            ang = math.atan2(y - cy, x - cx)
            da = ang - prev_ang
            if da > math.pi:
                da -= 2 * math.pi
            elif da < -math.pi:
                da += 2 * math.pi
            total_ang += da
            prev_ang = ang
        total_steps += L
        if (x, y, h) != (2 * gen, 2 * gen, 1):
            return False, f"gen {gen} ended at {(x, y, h)} != {(2*gen, 2*gen, 1)}"
        print(f"  gen {gen} ({5*gen:2d} laps, total={total_steps:7d}, L={L}): pose=({x},{y},{h}) revs={total_ang/(2*math.pi):.4f} |black|={len(b)} (+{len(b)-n0})")
    return True, f"PASSED {n_gens} gens ({5*n_gens} laps, {total_steps} steps)"


if __name__ == "__main__":
    neg = "--neg-control" in sys.argv
    paths = [a for a in sys.argv[1:] if not a.startswith("--")]
    for arg in paths:
        t0 = time.time()
        pts = load_board(arg)
        if neg:
            s = set(pts)
            if (0, 0) in s:
                s.remove((0, 0))
            else:
                s.add((0, 0))
            pts = sorted(s)
        ok, msg = verify(pts, n_gens=1 if neg else 4)
        print(f"{len(pts)} squares ({'NEG' if neg else 'POS'}): {msg} in {time.time()-t0:.2f}s")
        if not neg and not ok:
            sys.exit(1)
        if neg and ok:
            sys.exit(1)
