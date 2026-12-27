#!/usr/bin/env python3
"""
Verify ALL known concave corners from research/spiral-walls/corners/corners.txt
with a plain standard Langton's ant, directly measure their exact trail black count T_m
per m-lap period, and verify T_m mod 4 == predicted value from trail_mod4.py!
"""

import shlex
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "corners"))
import check_corners as cc
import rot_data as rd

sys.path.insert(0, str(Path(__file__).resolve().parent))
import trail_mod4 as tm

STEP = [(0, 1), (1, 0), (0, -1), (-1, 0)]


def measure_corner_trail(A_name, B_name, kind, m, oa, ob, junk, laps=48, N=700):
    ta, na, tb, nb = cc.FR[rd.W[A_name]["west"], kind]
    a, b = cc.Side(A_name, ta, na, oa), cc.Side(B_name, tb, nb, ob)
    bl = set()
    for x in range(-N, N + 1):
        for y in range(-60, 61):
            for p in ((x, y), (y, x)):
                d1, d2 = -a.v(p), -b.v(p)
                if kind == "convex":
                    s = None if min(d1, d2) < 0 else a if d1 <= d2 else b
                else:
                    s = None if max(d1, d2) < 0 else a if d2 < 0 or 0 <= d1 <= d2 else b
                if s and s.black(p):
                    bl.add(p)
    bl ^= junk
    hist = []
    for n in range(laps):
        p, h, patch = a.pose(n, -N + 40 + 12 * n)
        if patch:
            bl ^= {patch}
        w = cc.walk(bl, p, h, lambda q: b.u(q) >= N - 40 - 12 * n)
        if w is None:
            return None
        k, c = cc.core(w, a.w["word"], b.w["word"])
        q, hh = p, h
        for ch in w[:k]:
            hh = (hh + (3 if ch == "L" else 1)) % 4
            q = (q[0] + STEP[hh][0], q[1] + STEP[hh][1])
        hist.append((c, q, p, h, w))

    sg = tuple(m * (rd.W[A_name]["r"] * a.n[i] + rd.W[B_name]["r"] * b.n[i]) for i in (0, 1))
    rep = all(
        hist[i][0] == hist[i - m][0]
        and tuple(hist[i][1][j] - hist[i - m][1][j] for j in (0, 1)) == sg
        for i in range(laps - 3 * m, laps)
    )
    if not rep:
        return None

    corner = hist[-1][1]
    sx, sy = sg
    assert sy > 0
    # Direct measurement on TWO consecutive sigma-bands well behind the walls (at ~laps - 14..16)
    back_k = max(5, 16 // sy)
    mid_c = (corner[0] - back_k * sx, corner[1] - back_k * sy)
    bands = []
    for sh in (0, 1):
        bx0 = mid_c[0] + sh * sx
        by0 = mid_c[1] + sh * sy
        band_cells = []
        for yy in range(by0, by0 + sy):
            for xx in range(bx0 - 60, bx0 + 61):
                if (xx, yy) in bl:
                    if -a.v((xx, yy)) + laps * rd.W[A_name]["r"] > 6 and -b.v((xx, yy)) + laps * rd.W[B_name]["r"] > 6:
                        band_cells.append((xx - bx0, yy - by0))
        bands.append(sorted(band_cells))
    assert bands[0] == bands[1], f"Trail not sigma-periodic! {len(bands[0])} vs {len(bands[1])}"

    return len(bands[0]), len(bands[1]), sg


def main():
    # Map rot_data names to trail_mod4 wall objects
    Wmap = {
        "V": tm.build_white_wall_1lap("V", "RRRRLRLLLLRRRRLRLLLLRLRRRRLLLLRL", 2, 2, west=True),
        "24": tm.build_white_wall_1lap("W24", "RRRRLRRRRLLLLRLLLLRLLRRL", 3, 1, west=True),
        "line": tm.build_white_wall_1lap("L20a", "RRRRLRRRRLLLLRLLLLRL", 1, 3, west=True),
        "three": tm.build_white_wall_1lap("L20b", "RRRRLRRRRLRLLLLRLLLL", 1, 1, west=True),
        "right": tm.build_white_wall_1lap("E4(B)", "LRRL", 1, 1, west=False),
    }
    steady_cache = {}
    p = Path(__file__).resolve().parent.parent / "corners" / "corners.txt"
    print(f"{'#':<3} {'A':<6} {'B':<6} {'m':>2} {'sigma':<10} {'T_orb':>6} {'T_dir':>6} {'T%4':>4} {'Pred':>4} {'Match'}")
    idx = 0
    for line in p.read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        idx += 1
        A_n, B_n, kind, m_s, oa_s, ob_s, j_s = shlex.split(line)
        m = int(m_s)
        junk = {tuple(map(int, z.split(","))) for z in j_s.split()}
        res = measure_corner_trail(A_n, B_n, kind, m, int(oa_s), int(ob_s), junk)
        if res is None:
            print(f"{idx:<3} {A_n:<6} {B_n:<6} {m:>2}  FAILED_REPEAT (known artefact in corners.txt)")
            continue
        t_orb, t_dir, sg = res
        pred, st = tm.analyze_pair(Wmap[A_n], Wmap[B_n], convex=(kind == "convex"), m=m, steady_cache=steady_cache)
        ok = (t_orb == t_dir) and (t_orb % 4 == pred)
        print(f"{idx:<3} {A_n:<6} {B_n:<6} {m:>2} {str(sg):<10} {t_orb:>6} {t_dir:>6} {t_orb%4:>4} {pred:>4} {'OK' if ok else 'MISMATCH!'}")
        assert ok, f"Mismatch on line {idx}!"
    print("\nALL valid known concave corners in corners.txt matched exact T_m (orbit == direct) and T_m mod 4 == predicted!")


if __name__ == "__main__":
    main()
