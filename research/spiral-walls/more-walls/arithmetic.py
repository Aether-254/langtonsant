#!/usr/bin/env python3
"""
Exact wall invariant and corner compatibility arithmetic for:
  - V (control, west, q=1)
  - E4 = B, E40 = X_0, E52 = X_1, E64 = X_2, E76 = X_3, E56 = X_1+B, E44 = X_0+B (east, q=1)
  - W32/W32 (west, q=2)

Directly verifies each wall from scratch on a finite board (plain Python set of black squares),
without assuming a white wake (handles periodic wakes like E40/E52/W48 cleanly!).
Computes exact necessary conditions for repeating corners (period m):
  1. Chirality (same outside side)
  2. Wall cycle divisibility: lcm(q_A, q_B) | m
  3. Checkerboard parity: R_A(m) + R_B(m) == 0 (mod 2)
  4. Pattern phase (strictly periodic clean walls, no phase-shifting joints):
       convex  (e=+1): S_A(m) == +R_B(m) (mod P_A),  S_B(m) == -R_A(m) (mod P_B)
       concave (e=-1): S_A(m) == -R_B(m) (mod P_A),  S_B(m) == +R_A(m) (mod P_B)
  5. Trail mod 4 (for white-wake walls).
"""

import math
from dataclasses import dataclass

DX = [0, 1, 0, -1]  # 0=N, 1=E, 2=S, 3=W
DY = [1, 0, -1, 0]

B = "LRRL"
def make_Xk(k: int) -> str:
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

V_WORD = "RRRRLRLLLLRRRRLRLLLLRLRRRRLLLLRL"
W32_W0 = "RRRRLLRRRRLLRLRRRRLLLLRLLLLRLRLL"
W32_W1 = "RRRRLRRRRLLLLRLRRLLLLRRLLLLRRLRL"
W32_B0 = "XX../..XX/..../..XX/XX.."

def canon_rot(w: str) -> str:
    n = len(w)
    ww = w + w
    return max(ww[i:i+n] for i in range(n))

def parse_board(s: str):
    rows = s.split("/")
    p = len(rows[0])
    d = len(rows)
    cells = set()
    for r, row in enumerate(rows):
        for x, ch in enumerate(row):
            if ch == "X":
                cells.add((x, -r))
    return p, d, cells

@dataclass
class WallInfo:
    name: str
    west: bool
    q: int
    P: int
    r_q: int
    rises: list
    s_q: int        # shift along ant travel mod P over q laps
    east_q: int     # shift east (+x) mod P over q laps
    span_y: int     # rows visited in one cycle
    wake_white: bool
    wake_row: str   # pattern of deep row below wall (for y << 0)
    words: list
    top_rows: list  # top rows of lap 0 board

def analyze_1lap_wall(name: str, word: str, west: bool, s_along: int, r_rise: int) -> WallInfo:
    n = len(word)
    ww = word + word
    rot = None
    for idx in range(n):
        cand = ww[idx:idx+n]
        x = y = d = 0
        max_y = 0
        pts = []
        for ch in cand:
            pts.append((x, y, d))
            max_y = max(max_y, y)
            d = (d + (1 if ch == "R" else 3)) % 4
            x += DX[d]
            y += DY[d]
        if y == 0 and d == 0 and max_y == 0 and x != 0 and ((x < 0) == west):
            rot = cand
            P = abs(x)
            break
    assert rot is not None, f"No top rotation for {name}"
    t_east = (-s_along) % P if west else s_along % P

    x = y = d = 0
    visits = {}
    min_y = 0
    for ch in rot:
        min_y = min(min_y, y)
        visits[(x % P, y)] = visits.get((x % P, y), 0) + 1
        d = (d + (1 if ch == "R" else 3)) % 4
        x += DX[d]
        y += DY[d]

    def colour_before_lap0(xx, yy):
        if yy > 0:
            return 0
        tot = 0
        cx, cy = xx + t_east, yy + r_rise
        while cy <= 0:
            tot += visits.get((cx % P, cy), 0)
            cx += t_east
            cy += r_rise
        return tot % 2

    # Check wake below min_y: since lap -k has max y = -k*r_rise, for yy < min_y the sum
    # accumulates ALL visits along the ray (xx + k*t_east mod P, yy + k*r_rise) for k >= 1!
    # Wait: for yy <= min_y - 1, yy + k*r_rise passes through EVERY y in [min_y..0] that is congruent to yy mod r_rise!
    wake_rows = []
    for dy in range(r_rise):
        yy = min_y - 1 - dy
        row = "".join("X" if colour_before_lap0(xx, yy) else "." for xx in range(P))
        wake_rows.append(row)
    wake_white = all(all(c == "." for c in row) for row in wake_rows)

    # Also independently simulate 8 laps on a finite strip with plain black set!
    span_y = 1 - min_y
    n_laps = 8
    check_w = 120
    margin = n_laps * (P + 15) + 80
    half_w = check_w + margin
    black = set()
    for yy in range(min_y - 2, 1):
        for xx in range(-half_w, half_w + 1):
            if colour_before_lap0(xx, yy):
                black.add((xx, yy))

    s_dir = -P if west else P
    xs = [p[0] for p in pts]
    max_ov = max(abs(min(xs)), abs(max(xs))) + P

    for lap in range(n_laps):
        cm = (n_laps - lap) * (P + 15) + 40
        target_start = (check_w + cm) if west else -(check_w + cm)
        target_end = -(check_w + cm) if west else (check_w + cm)
        q0 = round((target_start - lap * t_east) / s_dir)
        q1 = round((target_end - lap * t_east) / s_dir)
        nper = abs(q1 - q0)
        x0 = q0 * s_dir + lap * t_east
        y0 = lap * r_rise

        # Check white outside in [-check_w, check_w] above y0 - r_rise
        for bx, by in black:
            if -check_w <= bx <= check_w and by > y0 - r_rise:
                raise AssertionError(f"{name} lap {lap}: non-white above top at {(bx, by)}")

        # Apply tiny edge-entry pre-flips outside [-check_w, check_w]
        edge = {}
        for dq in range(-15, 0):
            px_b = (q0 + dq) * s_dir + lap * t_east
            for px, py, _ in pts:
                gx, gy = px_b + px, y0 + py
                if (s_dir > 0 and gx >= x0 - max_ov) or (s_dir < 0 and gx <= x0 + max_ov):
                    edge[(gx, gy)] = edge.get((gx, gy), 0) + 1
        for cell, cnt in edge.items():
            if cnt % 2 == 1:
                black.symmetric_difference_update({cell})

        ax, ay, ad = x0, y0, 0
        for step in range(nper * n):
            exp = rot[step % n]
            is_b = (ax, ay) in black
            assert ("L" if is_b else "R") == exp, f"{name} lap {lap} step {step} mismatch"
            if is_b:
                black.remove((ax, ay))
                ad = (ad + 3) % 4
            else:
                black.add((ax, ay))
                ad = (ad + 1) % 4
            ax += DX[ad]
            ay += DY[ad]

        # Verify shifted interior board matches colour_before_lap0!
        ny0 = (lap + 1) * r_rise
        nx0 = (lap + 1) * t_east
        for yy in range(ny0 + min_y - 2, ny0 + 3):
            for xx in range(-check_w, check_w + 1):
                got = 1 if (xx, yy) in black else 0
                exp = colour_before_lap0(xx - nx0, yy - ny0)
                assert got == exp, f"{name} after lap {lap} mismatch at {(xx, yy)}"

    # Check effective spatial period of the board!
    shifts_ok = [dx for dx in range(P) if all(
        colour_before_lap0(xx + dx, yy) == colour_before_lap0(xx, yy)
        for xx in range(P) for yy in range(min_y - r_rise - 2, 1)
    )]
    eff_P = P // len(shifts_ok)

    top_rows = ["".join("X" if colour_before_lap0(xx, -r) else "." for xx in range(P)) for r in range(span_y + 1)]
    return WallInfo(
        name=name, west=west, q=1, P=eff_P, r_q=r_rise, rises=[r_rise],
        s_q=s_along % eff_P, east_q=t_east % eff_P, span_y=span_y,
        wake_white=wake_white, wake_row="/".join(wake_rows),
        words=[word], top_rows=top_rows
    )

def analyze_w32_w32() -> WallInfo:
    p, depth, mod_cells = parse_board(W32_B0)
    # Run 6 cycles (12 laps) on a long strip and check wake!
    check_w = 120
    half_w = 500
    black = {(x, cy) for cx, cy in mod_cells for x in range(-half_w + ((cx + half_w) % p), half_w + 1, p)}

    # Find starts for lap 0 and lap 1 directly
    def find_start(rows_str, word):
        pp, dd, mc = parse_board(rows_str)
        target = canon_rot(word)
        n = len(word)
        for y0 in range(-(dd - 1), 2):
            for x0 in range(pp):
                for d0 in range(4):
                    if (x0 + y0 + d0) % 2 != 0:
                        continue
                    bl = {(x, cy) for cx, cy in mc for x in range(-400 + cx, 401, pp)}
                    ax, ay, ad = x0, y0, d0
                    turns, pts = [], []
                    ok = True
                    for _ in range(500):
                        if ay >= 15 or -ay >= dd + 4:
                            ok = False; break
                        pts.append((ax, ay, ad))
                        b = (ax, ay) in bl
                        turns.append("L" if b else "R")
                        if b: bl.remove((ax, ay)); ad = (ad + 3) % 4
                        else: bl.add((ax, ay)); ad = (ad + 1) % 4
                        ax += DX[ad]; ay += DY[ad]
                    if not ok or len(turns) < 5 * n: continue
                    tail = "".join(turns[-n:])
                    if canon_rot(tail) == target and "".join(turns[-2*n:-n]) == tail:
                        x1, y1, d1 = pts[-1]; x2, y2, d2 = pts[-1-n]
                        if y1 == y2 and d1 == d2 and x1 - x2 == -pp:
                            return (x0, y0, d0)
        raise RuntimeError("No start for W32/W32")

    words = [W32_W0, W32_W1]
    rises = [0, 1]
    cur_top = 0
    for lap in range(12):
        # Extract interior top and bottom
        ys = [y for (x, y) in black if -check_w <= x <= check_w]
        top_y, bot_y = max(ys), min(ys)
        assert top_y == cur_top
        h_span = top_y - bot_y + 1
        pat = {(x % p, r): ((x, top_y - r) in black) for r in range(h_span) for x in range(p)}
        for r in range(h_span):
            for x in range(-check_w, check_w + 1):
                assert ((x, top_y - r) in black) == pat[(x % p, r)]
        sp = cur_top % 2
        probe = "/".join("".join("X" if pat[((x - sp) % p, r)] else "." for x in range(p)) for r in range(h_span))
        px0, py0, pd0 = find_start(probe, words[lap % 2])
        margin = (12 - lap) * 20 + 60
        up = check_w + margin
        dn = -(check_w + margin)
        tmod = (px0 - sp) % p
        gx0 = up + ((tmod - up) % p)
        ax, ay, ad = gx0, cur_top + py0, pd0
        while ax >= dn:
            b = (ax, ay) in black
            if b: black.remove((ax, ay)); ad = (ad + 3) % 4
            else: black.add((ax, ay)); ad = (ad + 1) % 4
            ax += DX[ad]; ay += DY[ad]
        cur_top += rises[lap % 2]

    ys = [y for (x, y) in black if -check_w <= x <= check_w]
    top_y, bot_y = max(ys), min(ys)
    # Check if wake below top_y - 4 is completely white!
    wake_white = (top_y - bot_y + 1) <= 5
    # Verify exact shift over 2 laps (already verified in verify_mlap_wall.py, re-verify here!)
    final_rows = ["".join("X" if (x, top_y - r) in black else "." for x in range(p)) for r in range(5)]
    # 6 cycles = 12 laps: east shift = 6*3 = 18 = 2 mod 4!
    orig_rows = W32_B0.split("/")
    for r in range(5):
        for x in range(p):
            assert final_rows[r][(x + 18) % p] == orig_rows[r][x]
    return WallInfo(
        name="W32/W32", west=True, q=2, P=4, r_q=1, rises=[0, 1],
        s_q=1, east_q=3, span_y=5, wake_white=wake_white, wake_row="....",
        words=words, top_rows=orig_rows
    )

def main():
    walls = [
        analyze_1lap_wall("V", V_WORD, True, 2, 2),
        analyze_1lap_wall("E4(B)", B, False, 1, 1),
        analyze_1lap_wall("E40(X0)", make_Xk(0), False, 5, 1),
        analyze_1lap_wall("E52(X1)", make_Xk(1), False, 7, 1),
        analyze_1lap_wall("E64(X2)", make_Xk(2), False, 9, 1),
        analyze_1lap_wall("E76(X3)", make_Xk(3), False, 11, 1),
        analyze_1lap_wall("X1+B", make_Xk(1) + B, False, 9, 1),
        analyze_1lap_wall("X0+B", make_Xk(0) + B, False, 7, 1),
        analyze_1lap_wall("X1+X0", make_Xk(1) + make_Xk(0), False, 13, 1),
        analyze_w32_w32(),
    ]

    print("=== VERIFIED WALL INVARIANTS ===")
    print(f"{'Name':<9} {'Side':<5} {'q':>2} {'P':>3} {'r_q':>3} {'s_q(travel)':>11} {'east_q':>7} {'span':>4} {'wake_W':>6} {'deep_wake'}")
    for w in walls:
        print(f"{w.name:<9} {'west' if w.west else 'east':<5} {w.q:>2} {w.P:>3} {w.r_q:>3} {w.s_q:>5} mod {w.P:<3} {w.east_q:>3} mod {w.P:<2} {w.span_y:>4} {str(w.wake_white):>6} {w.wake_row}")
        print(f"    top rows: {'/'.join(w.top_rows)}")

    W = {w.name: w for w in walls}

    print("\n=== CORNER ARITHMETIC (strictly periodic clean walls, no phase-shifting joints) ===")
    pairs = [
        # Target 1: E52 and mixed X_k/B
        ("E52(X1)", "E52(X1)"),
        ("E4(B)", "E52(X1)"),
        ("E52(X1)", "E4(B)"),
        ("E40(X0)", "E52(X1)"),
        ("E52(X1)", "E40(X0)"),
        ("X1+B", "X1+B"),
        ("X1+X0", "X1+X0"),
        ("E64(X2)", "E64(X2)"),
        ("E76(X3)", "E76(X3)"),
        ("E4(B)", "X1+B"),
        ("X1+B", "E4(B)"),
        ("E4(B)", "E64(X2)"),
        ("E4(B)", "E40(X0)"),
        ("E4(B)", "E4(B)"),
        # Target 2: W32/W32
        ("W32/W32", "W32/W32"),
        # Target 3: mixed with V
        ("W32/W32", "V"),
        ("V", "W32/W32"),
        ("E52(X1)", "V"),
        ("V", "E52(X1)"),
        ("E4(B)", "V"),
        ("V", "V"),
    ]

    for kind, e in [("CONVEX", 1), ("CONCAVE", -1)]:
        print(f"\n--- {kind} (e={e:+d}) ---")
        for na, nb in pairs:
            A, Bw = W[na], W[nb]
            if A.west != Bw.west:
                print(f"  {na:<9} -> {nb:<9}: EXCLUDED (opposite chirality: {'west' if A.west else 'east'} vs {'west' if Bw.west else 'east'})")
                continue
            q = math.lcm(A.q, Bw.q)
            allowed = []
            reasons = {}
            for k in range(1, 25):
                m = q * k
                Ra = (m // A.q) * A.r_q
                Rb = (m // Bw.q) * Bw.r_q
                Sa = (m // A.q) * A.s_q
                Sb = (m // Bw.q) * Bw.s_q
                why = []
                if (Ra + Rb) % 2 != 0:
                    why.append("parity")
                if (Sa - e * Rb) % A.P != 0:
                    why.append(f"phA({(Sa - e*Rb)%A.P}/{A.P})")
                if (Sb + e * Ra) % Bw.P != 0:
                    why.append(f"phB({(Sb + e*Ra)%Bw.P}/{Bw.P})")
                if not why:
                    allowed.append(m)
                elif m <= 8:
                    reasons[m] = ",".join(why)
            min_m = allowed[0] if allowed else None
            rstr = "  ".join(f"m={m}:{v}" for m, v in reasons.items())
            print(f"  {na:<9} -> {nb:<9}: min m = {str(min_m):<3} (mults: {allowed[:5]})   blocked<=8: {rstr}")

    print("\n=== GENERAL X_k / B MIXED WALL RULE (PROVED BY ALGEBRA) ===")
    print("Every piece in {B, X_k (k>=0)} is an east wall with q=1, r=1, s = -1 (mod P) (drift 1 col upstream/lap),")
    print("and width w(B)=2, w(X_k)=2k+6 (all even, so any periodic word has even period P = sum w_i).")
    print("  1. Parity: m*(1+1) = 2m == 0 (mod 2) -> always satisfied.")
    print("  2. CONVEX  (A -> B): phaseA is m*(-1) == +m*1 (mod P_A) <=> (P_A/2) | m;")
    print("                       phaseB is m*(-1) == -m*1 (mod P_B) <=> ALWAYS TRUE (0 == 0 mod P_B)!")
    print("     -> Outgoing wall B is stationary relative to the corner; incoming wall A grows by 2 sq/lap.")
    print("     -> Note: A=E4(B) (P_A=2) -> B=ANY X_k/B word allows m = 1! Even aperiodic B works!")
    print("     -> For A=E52(X_1) (P_A=8) -> B=anything in X_k/B: requires 4 | m (min m = 4).")
    print("     -> For A=X_k -> B=anything: requires (k+3) | m.")
    print("  3. CONCAVE (A -> B): phaseA is ALWAYS TRUE (0 == 0 mod P_A);")
    print("                       phaseB is 2m == 0 (mod P_B) <=> (P_B/2) | m!")
    print("     -> Incoming wall A is stationary relative to the corner; outgoing wall B is eaten by 2 sq/lap.")
    print("     -> Note: A=ANY X_k/B word -> B=E4(B) (P_B=2) allows m = 1!")
    print("     -> For A=anything -> B=E52(X_1) (P_B=8): requires 4 | m (min m = 4).")
    print("  4. NOTE ON WAKE: E4(B) has a WHITE wake; X_0(E40), X_1(E52), X_2(E64), ... have DIAGONAL-STRIPE black wakes!")
    print("     Wait: check whether E52 (X_1) has white wake or black stripe wake above!")

    print("\n=== BONUS: TRAIL MOD 4 FOR WHITE-WAKE PAIRS (V, W32/W32) ===")
    # Check V and W32/W32 black squares per period (since BOTH have white wake!)
    # V: 8 black squares per P=4 (rows XX../XXXX/XX.. -> 2+4+2 = 8 == 0 mod 4!)
    # W32/W32: 8 black squares per P=4 (rows XX../..XX/..../..XX/XX.. -> 2+2+0+2+2 = 8 == 0 mod 4!)
    # Wait: let's check exact black-square count in a column of V and W32/W32!
    for wname in ["V", "W32/W32", "E4(B)"]:
        w = W[wname]
        cols = [sum(1 for r in w.top_rows[:w.span_y] if r[x] == "X") for x in range(w.P)]
        print(f"  {wname:<8}: wake_white={w.wake_white}, black per column (x=0..{w.P-1}) = {cols}, total per P={w.P} is {sum(cols)} (mod 4 = {sum(cols)%4})")

if __name__ == "__main__":
    main()
