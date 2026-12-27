#!/usr/bin/env python3
"""
Independent analysis and time-reversal verification for Langton's ant corners.
Uses ONLY pure standard Langton's ant (R on white, L on black) on a plain Python set.

1. Control: concave corner of E4 (right) -> E4 (right), reverse in time -> convex corner eating 1-line diagonal tail.
2. Verify all 15 concave corners E52 (X_1) -> E4 (B) from results/corners_1.log for 60 laps (zero repairs).
3. Extract exact wake and corner trail for every one of the 15 corners (both directly from 60-lap final board
   and via exact infinite-object sum_k visits_0(p + k*sigma) mod 2).
4. Time-reverse the corners using J(p, d, C) = (p - v(d), (d+2)%4, C), verify 60 laps backwards with plain ant,
   and inspect the exact reversed walls and outside patterns.
"""

import json
import re
import sys
from collections import Counter
from pathlib import Path

DX = [0, 1, 0, -1]  # 0=N, 1=E, 2=S, 3=W
DY = [1, 0, -1, 0]

def make_xk(k: int) -> str:
    return (
        "RRRRL"
        + "RRLL" * k
        + "RRRR"
        + "LLRR" * k
        + "LLLL"
        + "RRLL" * k
        + "RLL"
        + "RRRRLLRLRRRRLLLLRLLRLRRL"
    )

def swap_rev(w: str) -> str:
    return "".join("L" if c == "R" else "R" for c in reversed(w))

def canon_rot(w: str) -> str:
    n = len(w)
    ww = w + w
    return min(ww[i:i+n] for i in range(n))

def walk_word(word: str, d0: int):
    x = y = 0
    d = d0
    tr = []
    for ch in word:
        tr.append((x, y, d))
        d = (d + (1 if ch == "R" else 3)) % 4
        x += DX[d]
        y += DY[d]
    return tr, (x, y, d)

class EastWall:
    """1-lap East wall in REAL standard Langton's ant coords: travels East (+x), outside North (+y)."""
    def __init__(self, name: str, raw_word: str, t_raw: int, h: int = 1):
        self.name = name
        self.raw_word = raw_word
        self.h = h
        found = None
        for d0 in range(4):
            tr, (dx, dy, fd) = walk_word(raw_word, d0)
            if fd == d0 and dy == 0 and dx > 0:
                i = max(range(len(tr)), key=lambda idx: (tr[idx][1], -idx))
                rot = raw_word[i:] + raw_word[:i]
                d_rot = tr[i][2]
                found = (rot, d_rot, dx)
                break
        assert found is not None, f"No east rotation for {name}"
        self.word, self.d0, self.P = found
        tr, (dx, dy, fd) = walk_word(self.word, self.d0)
        assert fd == self.d0 and dy == 0 and dx == self.P
        self.visits = Counter((px % self.P, py) for px, py, _ in tr)
        self.min_y = min(py for _, py, _ in tr)
        self.t_east = t_raw % self.P

        # Compute pre-lap colour function and verify
        def count_col(x0: int, y0: int) -> int:
            if y0 > 0:
                return 0
            tot = 0
            cx, cy = x0, y0
            for _ in range(80):
                cx += self.t_east
                cy += self.h
                if cy > 0:
                    break
                tot += self.visits[(cx % self.P, cy)]
            return tot % 2

        self.count_col = count_col
        # Deep wake: sum of ALL visits on the diagonal ray (x + k*t_east, y + k*h)
        # For y < min_y, every k >= 1 such that min_y <= y + k*h <= 0 is included.
        # Since h = 1, for a given diagonal diagonal_id = (x - t_east * y) mod P:
        self.wake_diag = {}
        for d_id in range(self.P):
            # Take y = min_y - 5, x = d_id + t_east * y
            tot = 0
            for yy in range(self.min_y, 1):
                xx = (d_id + self.t_east * yy) % self.P
                tot += self.visits[(xx, yy)]
            self.wake_diag[d_id] = tot % 2

        # Mid-wall start patch in REAL coords
        bd = {}
        self.patch = []
        cx, cy, cd = 0, 0, self.d0
        for step in range(len(self.word) * 20):
            ch = self.word[step % len(self.word)]
            want = 1 if ch == "L" else 0
            if (cx, cy) not in bd:
                bd[(cx, cy)] = self.count_col(cx, cy)
            if bd[(cx, cy)] != want:
                assert step < len(self.word) * 8
                self.patch.append((cx, cy))
                bd[(cx, cy)] = want
            bd[(cx, cy)] ^= 1
            cd = (cd + (1 if ch == "R" else 3)) % 4
            cx += DX[cd]
            cy += DY[cd]

    def ideal(self, lap: int, p_off: int, x: int, y: int) -> int:
        rx = x - p_off - lap * self.t_east
        ry = y - lap * self.h
        if ry > 0:
            return 0
        while ry < -40:
            rx += self.t_east
            ry += self.h
        return self.count_col(rx, ry)

    def deep_wake(self, p_off: int, x: int, y: int) -> int:
        """Exact color in the deep wake (y << 0, independent of lap!) of this wall with offset p_off."""
        # Note: in lap 0, rx = x - p_off, ry = y. Deep wake depends only on (rx - t_east * ry) mod P!
        # Wait: check invariance under lap shift (x -> x + t_east, y -> y + h):
        # (rx - t_east*ry) shifts by (t_east - t_east*1) = 0 mod P! YES!
        d_id = ((x - p_off) - self.t_east * y) % self.P
        return self.wake_diag[d_id]


def match_suffix(word: str, target: str) -> tuple[int, int]:
    n = len(target)
    best_len, best_k = 0, 0
    for k in range(n):
        cnt = 0
        while cnt < len(word) and word[-1 - cnt] == target[(k - cnt) % n]:
            cnt += 1
        if cnt > best_len:
            best_len, best_k = cnt, k
    return best_len, best_k


def simulate_concave_and_reverse(A: EastWall, B: EastWall, pa_search: int, pb_search: int,
                                 flips_search: list[tuple[int, int]], laps: int = 60,
                                 label: str = "", verbose: bool = True):
    """
    1. Run `laps` laps of concave corner A -> B in REAL standard Langton's ant coords (ZERO repairs).
    2. Extract steady period m, exact infinite visits, exact deep wake+trail along sigma = m*(-1, +1).
    3. Time-reverse the final board and ant using J(p, d, C) = (p - v(d), (d+2)%4, C),
       and run `laps` laps BACKWARDS using pure standard Langton's ant (ZERO repairs),
       verifying we return to the exact initial state AND checking the reversed convex corner!
    """
    pa_real = (-pa_search) % A.P
    pb_real = (-pb_search) % B.P
    flips_real = {(-x, y) for (x, y) in flips_search}

    # For East concave corner:
    #   Wall A runs East (+x), outside North (+y), inside South (-y).
    #   Wall B runs North (+y), outside West (-x), inside East (+x).
    #   Local B coords: (xb, yb) = (y, -x) where +xb is travel (North), +yb is outside (West).
    def clean_col(x: int, y: int) -> int:
        o1 = y
        xb, o2 = y, -x
        if o1 > 0 and o2 > 0:
            return 0
        if o2 > 0:
            return A.ideal(0, pa_real, x, y)
        if o1 > 0:
            return B.ideal(0, pb_real, xb, o2)
        if o1 >= o2:
            return A.ideal(0, pa_real, x, y)
        return B.ideal(0, pb_real, xb, o2)

    board: dict[tuple[int, int], int] = {}
    def read(p: tuple[int, int]) -> int:
        if p not in board:
            board[p] = clean_col(p[0], p[1]) ^ (1 if p in flips_real else 0)
        return board[p]

    pad_a = B.h + 2 * A.P + 4
    pad_b = A.h + 2 * B.P + 4
    R = 24

    lap_records = []  # store (sx, sy, sd, end_x, end_y, end_d, n_steps, word, mid, corner_w, patch_cells, path)

    for n in range(laps):
        h1 = n * A.h
        h2 = n * B.h
        cx, cy = -h2, h1
        dist = 140 + (laps - n) * max(pad_a, pad_b)
        x_approx = cx - dist
        target = (pa_real + n * A.t_east) % A.P
        sx = x_approx - (x_approx - target) % A.P
        sy = h1
        sd = A.d0

        patch_cells = []
        for dx_p, dy_p in A.patch:
            p = (sx + dx_p, sy + dy_p)
            board[p] = 1 - read(p)
            patch_cells.append(p)

        stop_y = cy + dist
        ax, ay, ad = sx, sy, sd
        turns = []
        path = []
        i0 = i1 = None
        record_path = (n >= laps - 12)
        while ay < stop_y:
            if i0 is None and abs(ax - cx) <= R and abs(ay - cy) <= R:
                i0 = len(turns)
            if i0 is not None and i1 is None and ay >= cy + R:
                i1 = len(turns)
            c = read((ax, ay))
            if record_path:
                path.append((ax, ay, ad, c))
            board[(ax, ay)] = 1 - c
            if c == 1:
                turns.append("L")
                ad = (ad + 3) % 4
            else:
                turns.append("R")
                ad = (ad + 1) % 4
            ax += DX[ad]
            ay += DY[ad]
            if len(turns) > 600000:
                raise RuntimeError(f"{label}: runaway on lap {n}")

        word = "".join(turns)
        i_dev = 0
        while i_dev < len(word) and word[i_dev] == A.word[i_dev % len(A.word)]:
            i_dev += 1
        e_len, _ = match_suffix(word, B.word)
        assert e_len >= 4 * len(B.word), f"{label}: lap {n} failed to settle on B (e_len={e_len})"
        mid = word[i_dev:len(word) - e_len]
        cw = word[i0:i1] if (i0 is not None and i1 is not None) else ""
        lap_records.append({
            "lap": n, "sx": sx, "sy": sy, "sd": sd,
            "ex": ax, "ey": ay, "ed": ad,
            "steps": len(turns), "word": word, "mid": mid, "cw": cw,
            "patch_cells": patch_cells, "path": path,
            "cx": cx, "cy": cy,
        })

    # Detect period m
    found_m = None
    for m in range(1, 13):
        if all(lap_records[i]["cw"] == lap_records[i - m]["cw"] for i in range(laps - 2 * m - 6, laps)):
            found_m = m
            break
    assert found_m is not None, f"{label}: no period detected!"

    # --- EXACT TRAIL ANALYSIS ---
    # Corner moves by sigma = found_m * (-B.h, +A.h) = found_m * (-1, +1) per period!
    sg_x, sg_y = -found_m * B.h, found_m * A.h
    # Every diagonal ray parallel to sigma = (-1, +1) is indexed by s = x + y!
    # Wait: (x + sg_x) + (y + sg_y) = x + y + m*(-1 + 1) = x + y!
    # Wait: if m > 1, a ray p + Z*sigma has m distinct sub-phases mod m (indexed by x mod m),
    # whereas if m = 1, EVERY cell on the diagonal x + y = s belongs to the SAME sigma-orbit!
    # Let's check BOTH:
    # (a) Exact infinite-object visits sum_k visits_0(p + k*sigma) mod 2 from the last `found_m` laps.
    # (b) Direct reading of the actual simulated board deep behind the corner (e.g., around laps 25..40).

    # Build visits counter for last `found_m` laps
    tot_visits = Counter()
    for rec in lap_records[-found_m:]:
        for (px, py, _, _) in rec["path"]:
            tot_visits[(px, py)] += 1

    # Also verify infinite-object self-consistency around the last corner
    last_cx, last_cy = lap_records[-1]["cx"], lap_records[-1]["cy"]
    # For each diagonal s = x + y in [-40, 40], check color deep behind corner!
    # Pick a point deep behind the corner: e.g. at lap `mid_lap = laps // 2`, corner is (-mid_lap, +mid_lap).
    # Deep behind the corner at that lap means shifted by -15 * sigma = (+15*m, -15*m) -> well inside the region
    # traversed by laps ~10..45, and untouched by laps >= 48!
    # Wait: let's be even more careful!
    # On lap n, corner is at (-n, n), so x + y = 0 is the corner diagonal!
    # For a point (x, y) with x + y = s:
    #   If s << 0 (say s = -30), it lies behind Wall A (x < -n, y < n).
    #   If s >> 0 (say s = +30), it lies behind Wall B (x > -n, y > n).
    #   Along the ray x + y = s, let's take y = 25 (so x = s - 25).
    #   At lap n = 25..35, the corner passes around (-30, 30), and by lap 60 the corner is at (-60, 60),
    #   which is 30 rows past y = 25 (well past Wall A depth ~5 and Wall B depth ~2)!
    #   Wait: check that no lap >= 55 ever touches (x, y) with y = 20, x = s - 20 for |s| <= 30!
    #   Actually, let's check both direct board at multiple y values (y = 15, 20, 25, 30) AND the visits sum!

    diag_direct = {}
    for s in range(-32, 33):
        # Check periodicity along sigma for m = found_m
        vals = []
        for k in range(found_m):
            # Sample at 3 points along the same sigma-orbit deep behind the corner:
            # y_base = 20 + k, x_base = s - y_base
            # Shift by j * sigma = (-j*m, +j*m) -> y = 20 + k + j*m
            samples = []
            for j in range(3):
                yy = 18 + k + j * found_m
                xx = s - yy
                samples.append(read((xx, yy)))
            assert len(set(samples)) == 1, f"{label}: trail not settled at s={s}, k={k}: {samples}"
            vals.append(samples[0])
        diag_direct[s] = vals

    # Compare with exact infinite-object sum over visits_0 of last `found_m` laps!
    # Pick a point on the same orbit inside the last m laps' span:
    # Last m laps are around corner (-laps, +laps), i.e. y ~ laps - 1.
    # Summing tot_visits[(xx + k*sg_x, yy + k*sg_y)] over k in -40..40 covers EVERY lap of the infinite periodic corner!
    # Wait: we must only sum over points far from the cut endpoints of the finite lap!
    # In lap n ~ 59, dist >= 140, so the finite lap extends >= 140 squares along A (x <= -60 - 140) and B (y >= 60 + 140).
    # For |s| <= 32, a point with y = 55, x = s - 55 has distance ~5..40 from corner (-59, 59).
    # Every visit along its sigma-ray happens within distance <= 35 of the corner (or along A/B well within 140)!
    diag_inf = {}
    for s in range(-32, 33):
        vals = []
        for k in range(found_m):
            # Choose representative (xx, yy) with yy == (18 + k) mod found_m, near yy ~ 50
            yy = 18 + k + ((50 - 18) // found_m) * found_m
            xx = s - yy
            tot = sum(tot_visits[(xx + j * sg_x, yy + j * sg_y)] for j in range(-60, 61)) % 2
            vals.append(tot)
        diag_inf[s] = vals
        assert diag_inf[s] == diag_direct[s], (
            f"{label}: MISMATCH between direct board and infinite visits at s={s}: direct={diag_direct[s]} vs inf={diag_inf[s]}"
        )

    # Compare against bulk wake of A (for s << 0) and bulk wake of B (for s >> 0)
    # Note: for EastWall A, deep_wake(pa_real, x, y) depends on (x - pa_real - t_east_A * y) mod P_A.
    # For X_k and B, t_east_A = -1 mod P_A!
    # WAIT A SECOND! Look at (x - (-1)*y) mod P_A = (x + y) mod P_A = s mod P_A!!
    # The diagonal stripes of A's wake are LITERALLY parallel to sigma = (-1, +1) (constant x + y = s)!!
    # What about Wall B? B has local (xb, yb) = (y, -x), so deep_wake_B depends on (xb - t_east_B * yb) = (y + t_east_B * x) mod P_B.
    # When t_east_B = -1 mod P_B (true for ALL X_k and B!), y - x is NOT constant along x + y = s (it changes by +2 per lap)!
    # Wait: for B = E4, P_B = 1 and wake is ALL WHITE anyway!
    wake_a_by_s = {}
    wake_b_by_s = {}
    for s in range(-32, 33):
        yy = 20
        xx = s - yy
        wake_a_by_s[s] = A.deep_wake(pa_real, xx, yy)
        wake_b_by_s[s] = B.deep_wake(pb_real, yy, -xx)

    # Check convergence to wake_A for s <= -20 and wake_B for s >= +20!
    for s in range(-32, -20):
        assert all(v == wake_a_by_s[s] for v in diag_direct[s]), f"{label}: did not match wake_A at s={s}"
    for s in range(20, 33):
        assert all(v == wake_b_by_s[s] for v in diag_direct[s]), f"{label}: did not match wake_B at s={s}"

    # Find exact seam interval [s_min, s_max] where diag_direct[s] differs from wake_A (for s < 0) or wake_B (for s >= 0)
    # Wait: even better, since wake_A is periodic for all s and wake_B is white (for E4),
    # let's print the entire strip s in [-16, +16] and ALSO mark where it matches wake_A vs wake_B!
    # Specifically, find the largest s_A_end such that for all s <= s_A_end, diag_direct[s] == [wake_a_by_s[s]]*m
    # and smallest s_B_start such that for all s >= s_B_start, diag_direct[s] == [wake_b_by_s[s]]*m!
    s_a_end = -32
    while s_a_end < 32 and all(v == wake_a_by_s[s_a_end + 1] for v in diag_direct[s_a_end + 1]):
        s_a_end += 1
    s_b_start = 32
    while s_b_start > -32 and all(v == wake_b_by_s[s_b_start - 1] for v in diag_direct[s_b_start - 1]):
        s_b_start -= 1

    # --- INDEPENDENT TIME-REVERSAL VERIFICATION (60 LAPS BACKWARDS, PLAIN ANT) ---
    # Take the exact board after lap `laps - 1`, and run ALL `laps` laps in reverse order!
    # Wait: on lap n (n = laps-1 down to 0), forward ant ended at (ex, ey, ed).
    # Apply J: reversed ant starts at (ex - DX[ed], ey - DY[ed], (ed + 2) % 4)
    # and runs EXACTLY `rec["steps"]` steps of PURE STANDARD LANGTON'S ANT!
    # After those steps, it MUST arrive at J(sx, sy, sd) = (sx - DX[sd], sy - DY[sd], (sd + 2) % 4),
    # with turn word EQUAL to swap_rev(rec["word"]), and then we undo the far-upstream patch_cells of lap n!
    # At the end of all `laps` reversed laps, EVERY square in the board MUST equal its exact initial state before lap 0!
    rev_board = dict(board)
    rev_mid_words = []
    rev_entry_word_B = swap_rev(B.word)
    rev_exit_word_A = swap_rev(A.word)

    for n in range(laps - 1, -1, -1):
        rec = lap_records[n]
        rx = rec["ex"] - DX[rec["ed"]]
        ry = rec["ey"] - DY[rec["ed"]]
        rd = (rec["ed"] + 2) % 4
        rturns = []
        for _ in range(rec["steps"]):
            c = rev_board.get((rx, ry), 0)
            rev_board[(rx, ry)] = 1 - c
            if c == 1:
                rturns.append("L")
                rd = (rd + 3) % 4
            else:
                rturns.append("R")
                rd = (rd + 1) % 4
            rx += DX[rd]
            ry += DY[rd]
        rword = "".join(rturns)
        # Verify exact reversal!
        assert (rx, ry, rd) == (rec["sx"] - DX[rec["sd"]], rec["sy"] - DY[rec["sd"]], (rec["sd"] + 2) % 4), (
            f"{label}: time reversal pose mismatch on lap {n}!"
        )
        assert rword == swap_rev(rec["word"]), f"{label}: time reversal word mismatch on lap {n}!"
        # Undo the far-upstream patch applied before lap n
        for p in rec["patch_cells"]:
            rev_board[p] = 1 - rev_board[p]
        if n >= laps - found_m:
            rev_mid_words.append(swap_rev(rec["mid"]))

    # Verify the ENTIRE board returned identically to initial state!
    for p, val in rev_board.items():
        init_val = clean_col(p[0], p[1]) ^ (1 if p in flips_real else 0)
        assert val == init_val, f"{label}: time reversal board mismatch at {p}: got {val}, expected {init_val}"

    # Verify reversed words on the reversed convex corner!
    # Entry is along B^rev (traveling South -y, outside East +x), exit is along A^rev (traveling West -x, outside South -y)!
    # Check that last reversed lap starts with many copies of rev_entry_word_B and ends with many copies of rev_exit_word_A!
    last_rword = swap_rev(lap_records[-1]["word"])
    # Check that rev_entry_word_B appears periodically at the start of last_rword and rev_exit_word_A at the end
    assert rev_exit_word_A in last_rword[-5 * len(A.word):], "Reversed exit word mismatch"
    assert rev_entry_word_B in last_rword[:5 * len(B.word)], "Reversed entry word mismatch"

    # Extract concise summary
    strip_str = "".join("X" if diag_direct[s][0] else "." for s in range(-16, 17))
    wakea_str = "".join("X" if wake_a_by_s[s] else "." for s in range(-16, 17))
    # Count black diagonals in s in [s_a_end+1 .. s_b_start-1] (or for s >= 0 if B is white)
    if verbose:
        mids = [lap_records[laps - found_m + k]["mid"] for k in range(found_m)]
        print(f"[{label}] VERIFIED {laps} laps fwd + {laps} laps TIME-REVERSED (exact!) | m={found_m} | pa={pa_search}({pa_real}), pb={pb_search}({pb_real})")
        print(f"  fwd mid_word(s) (len {[len(z) for z in mids]}): {mids}")
        print(f"  rev mid_word(s) (B^rev -> A^rev): {[swap_rev(z) for z in mids]}")
        print(f"  s=-16..+16 (0 at center): {strip_str[:16]}|{strip_str[16]}|{strip_str[17:]}")
        print(f"  wake_A ref (s=-16..+16):  {wakea_str[:16]}|{wakea_str[16]}|{wakea_str[17:]}")
        # Also show which diagonals s > s_a_end are black (trail in the B-side/seam)!
        extra_blacks = [s for s in range(s_a_end + 1, 33) if any(diag_direct[s])]
        print(f"  matches wake_A for s <= {s_a_end}, matches wake_B for s >= {s_b_start}; black rays for s > {s_a_end}: {extra_blacks}")

    return {
        "label": label,
        "m": found_m,
        "pa_search": pa_search, "pb_search": pb_search,
        "pa_real": pa_real, "pb_real": pb_real,
        "flips_search": flips_search,
        "mids": [lap_records[laps - found_m + k]["mid"] for k in range(found_m)],
        "diag": {s: diag_direct[s] for s in range(-24, 25)},
        "wake_a": {s: wake_a_by_s[s] for s in range(-24, 25)},
        "s_a_end": s_a_end,
        "s_b_start": s_b_start,
        "strip": strip_str,
    }


def main():
    E4 = EastWall("E4", "LRRL", 1, 1)
    E52 = EastWall("E52", make_xk(1), 7, 1)
    E40 = EastWall("E40", make_xk(0), 5, 1)
    E64 = EastWall("E64", make_xk(2), 9, 1)
    X1B = EastWall("X1B", make_xk(1) + "LRRL", 9, 1)

    print("=== WALL WAKE & REVERSAL PROPERTIES ===")
    for w in [E4, E40, E52, E64, X1B]:
        nr = w.word.count("R")
        nl = w.word.count("L")
        rev_w = swap_rev(w.word)
        same_up_to_rot = (canon_rot(w.word) == canon_rot(rev_w))
        wake_str = "".join("X" if w.wake_diag[d] else "." for d in range(w.P))
        print(f"  {w.name:<4}: len={len(w.word):2d} P={w.P:2d} #R={nr:2d} #L={nl:2d} #R-#L={nr-nl:+d} | wake(P)={wake_str} (blacks={wake_str.count('X')}) | W^rev==W? {same_up_to_rot}")
        print(f"        fwd: {w.word}")
        print(f"        rev: {rev_w}")

    # Also check E48 from forward/README.md!
    E48_word = "RRRRLLRLRRRRLLLLRLRRLLLLRRLRRRRLLLLRLRRRRLLLLRLL"
    print(f"\n  Bonus check E48: len={len(E48_word)}, #R={E48_word.count('R')}, #L={E48_word.count('L')}, #R-#L={E48_word.count('R')-E48_word.count('L'):+d}")

    print("\n=== CONTROL: right (E4) -> right (E4) CONCAVE REVERSAL ===")
    # Check E4 -> E4 concave with NO flips (the walls meet directly!)
    # Wait: let's find the parity-valid (pa, pb) for E4 -> E4 concave!
    # E4 has P=2 (raw word LRRL moves +2 east), wait: in EastWall, P=2!
    # Check E4's pose:
    print(f"  E4 word={E4.word}, P={E4.P}, d0={E4.d0}, patch={E4.patch}")
    # Fill the corner square (1, 0) in real coords (= (-1, 0) in search coords) where Wall B's x=1 line meets y=0!
    ctrl = simulate_concave_and_reverse(E4, E4, 0, 1, [(-1, 0)], laps=60, label="CONTROL E4->E4")
    # Check that the trail is EXACTLY ONE diagonal black line!
    black_diags = [s for s in range(-24, 25) if any(ctrl["diag"][s])]
    print(f"  CONTROL CHECK: black diagonals in [-24, 24] = {black_diags} (expected: EXACTLY 1 diagonal!)")
    assert len(black_diags) == 1, f"Control failed! Expected 1 diagonal, got {black_diags}"
    print("  CONTROL PASSED: reversed E4->E4 concave corner is convex E4->E4 eating a single diagonal tail of 1 black square/lap!")

    # Independent finite-tail test of the reversed control!
    print("\n=== ALL 15 CONCAVE CORNERS E52 -> E4 FROM results/corners_1.log ===")
    log_path = Path(__file__).resolve().parent.parent / "more-walls" / "results" / "corners_1.log"
    lines = [ln.strip() for ln in log_path.read_text().splitlines() if ln.startswith("FOUND E52 E4 concave")]
    print(f"Found {len(lines)} corners in corners_1.log")
    results = []
    for idx, ln in enumerate(lines, 1):
        m_ph = re.search(r"phases=(\d+),(\d+)", ln)
        m_fl = re.search(r"flip=(.*)$", ln)
        pa_s, pb_s = int(m_ph.group(1)), int(m_ph.group(2))
        fl_str = m_fl.group(1).strip()
        flips = [tuple(map(int, q.split(","))) for q in fl_str.split()] if fl_str else []
        res = simulate_concave_and_reverse(E52, E4, pa_s, pb_s, flips, laps=60, label=f"C{idx:02d}")
        results.append(res)

    print("\n=== SUMMARY TABLE OF ALL 15 E52 -> E4 CONCAVE CORNERS ===")
    print(f"{'ID':<4} {'pa_r':>4} {'pb_r':>4} {'m':>2} {'mid_len':>7} {'s_A_end':>7} {'s_B_st':>6} {'seam_len':>8} {'black_in_seam':>13} {'mid_word'}")
    for r in results:
        mid0 = r["mids"][0]
        # Notice: for s <= s_A_end it matches wake_A; for s >= s_B_start it matches wake_B (= white).
        # Wait: what if s_A_end >= s_B_start - 1? That would mean wake_A transitions DIRECTLY to white wake_B with NO extra trail!
        seam_range = range(r["s_a_end"] + 1, r["s_b_start"])
        seam_blacks = sum(1 for s in seam_range if r["diag"][s][0])
        # Also count total black rays modulo 4!
        # Let's define a canonical reference cut at s = 0:
        # excess_blacks = sum_{s=-24..24} (diag[s] - (wake_A[s] if s < 0 else 0))
        excess = sum(r["diag"][s][0] - (r["wake_a"][s] if s < 0 else 0) for s in range(-24, 25))
        print(f"{r['label']:<4} {r['pa_real']:>4} {r['pb_real']:>4} {r['m']:>2} {len(mid0):>7} {r['s_a_end']:>7} {r['s_b_start']:>6} {max(0, r['s_b_start']-r['s_a_end']-1):>8} {seam_blacks:>13} (excess@0={excess:+d}, mod4={excess%4})  {mid0[:50]}{'...' if len(mid0)>50 else ''}")

if __name__ == "__main__":
    main()
