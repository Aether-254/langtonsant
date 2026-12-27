#!/usr/bin/env python3
"""
Comprehensive independent plain-ant test suite for all proved theorems in REPORT.md:
  1. Geometry & shift check: Eastbound A moves (-1,+1), Southbound B (90 CW) moves (+1,+1) = sigma_1.
     So convex corner creates 2 cols/lap on A and 0 cols/lap on B (B is stationary).
     Concave corner (Northbound B = 90 CCW, moves (-1,-1), sigma=(-1,+1)): A is stationary, B loses 2 cols/lap.
  2. Exact Wall-A strip invariant Phi_A(a, 0) = m + 4*m*n_X - 5*n_X - 2*sum_{X_k}(x_r + k)
     and mod-4 law Phi_A(a, 0) == m - n_X - 2*sum(k) == n_B + 2*n_X - sum(k) (mod 4),
     plus wake overhang {-2, -1, 2k, 2k+3} and diagonal cut spills delta_A, delta_B.
  3. Live plain-ant tests of exact & mod-4 conservation laws on known corners (+ negative controls):
     - 3A: Tail-eating convex B -> B (m=1): exact T_1 = -1 == 3 (mod 4), #R-#L = T_1 + 2 = +1.
     - 3B: Concave E52 (X_1) -> E4 (B) (m=1, non-white wake!): exact diagonal-box law + trail count.
     - 3C: Concave E4 (B) -> E4 (B) (m=1, white wake): exact T_1 = 1 == 1 (mod 4).
     - 3D: Convex V -> V (m=2, white wake): exact T_2 = 14 == 2 (mod 4).
  4. Outermost Diagonal Theorem, forced 6-step LRRRRL breakthrough motif, |S_t| >= 2,
     and Top-Row Domino Law verified on:
     - 4A: V -> V convex corner (NW tip, m=2)
     - 4B: Langton's 104-step highway oriented NE (+2, +2 per 104 steps)
     - 4C: Negative control (1 pre-placed black square outside breaks forced LRRRRL).

All simulations use a plain standard Langton's ant (white->R->black, black->L->white) on a dict/set.
"""

import random
from collections import Counter

DX = [0, 1, 0, -1]  # 0=N, 1=E, 2=S, 3=W
DY = [1, 0, -1, 0]
DN = ["N", "E", "S", "W"]

def make_word(piece):
    if piece == "B":
        return "LRRL"
    assert piece[0] == "X"
    k = int(piece[1:])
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

def piece_width(piece):
    return 2 if piece == "B" else 6 + 2 * int(piece[1:])

def walk(word, x0=0, y0=0, d0=1):
    x, y, d = x0, y0, d0
    steps = []
    for ch in word:
        steps.append((x, y, d, ch))
        d = (d + (1 if ch == "R" else 3)) % 4
        x += DX[d]
        y += DY[d]
    return steps, (x, y, d)

def build_east_wall(seq):
    P = sum(piece_width(p) for p in seq)
    visits = Counter()
    cx = 0
    for p in seq:
        steps, (nx, ny, nd) = walk(make_word(p), cx, 0, 1)
        assert (nx, ny, nd) == (cx + piece_width(p), 0, 1)
        for sx, sy, _, _ in steps:
            visits[(sx % P, sy)] += 1
        cx = nx

    def C0(x, y):
        if y >= 3:
            return 0
        tot = 0
        for mp in range(y - 3, min(0, y + 2)):
            tot += visits[((x + mp) % P, y - mp)]
        return tot % 2

    def wake(u):
        return C0(u + 2, -2)

    return P, visits, C0, wake

# ==============================================================================
# TEST 1: Geometry and shifts of Eastbound A and Southbound B (90 deg CW)
# ==============================================================================
def test_1_shifts():
    print("=== TEST 1: SHIFT VECTORS OF EASTBOUND A AND SOUTHBOUND B (90 CW) ===")
    seq = ["X1", "B", "X0"]
    P, _, C0_E, _ = build_east_wall(seq)
    full_w = "".join(make_word(p) for p in seq)

    # Plain ant simulation of Eastbound A over 3 laps (5 copies of seq)
    # Build board on [-30, 3*P + 30] x [-10, 10]
    def run_plain_wall(rotate_cw):
        # rotate_cw=False: Eastbound A, start (0, 0, E), shift should be (-1, +1)
        # rotate_cw=True:  Southbound B, map (x, y) -> (y, -x), start (0, 0, S), shift should be (+1, +1)
        board = {}
        def orig(x, y):
            return C0_E(-y, x) if rotate_cw else C0_E(x, y)
        def read(p):
            if p not in board:
                board[p] = orig(p[0], p[1])
            return board[p]

        # Run 3 laps across shrinking range so each lap starts strictly inside earlier laps!
        for lap in range(3):
            start_copy = -4 + lap  # -4, -3, -2
            n_reps = 9 - 2 * lap   # 9, 7, 5 (always covers [0, 2*P]!)
            # Apply Universal Seam on column/row just behind start:
            if not rotate_cw:
                sx, sy, sd = start_copy * P - lap, lap, 1
                # Seam at (sx - 1, sy + 1) = 1, (sx - 1, sy) = 0
                board[(sx - 1, sy + 1)] = 1
                board[(sx - 1, sy)] = 0
            else:
                sx, sy, sd = lap, -start_copy * P + lap, 2
                # Under (x,y)->(y,-x): (-1,+1)->(+1,+1), (-1,0)->(0,+1)
                board[(sx + 1, sy + 1)] = 1
                board[(sx, sy + 1)] = 0
            ax, ay, ad = sx, sy, sd
            for rep in range(n_reps):
                for ch in full_w:
                    c = read((ax, ay))
                    got = "L" if c == 1 else "R"
                    assert got == ch, f"Mismatch rot={rotate_cw} lap={lap} rep={rep}"
                    board[(ax, ay)] = 1 - c
                    ad = (ad + (3 if c == 1 else 1)) % 4
                    ax += DX[ad]
                    ay += DY[ad]
            # Verify board in middle region shifted by (-1,+1) [East] or (+1,+1) [South]!
            if not rotate_cw:
                for x in range(0, 2 * P):
                    for y in range(-3, 6):
                        assert read((x, y)) == orig(x + (lap + 1), y - (lap + 1))
            else:
                for y in range(-2 * P, 0):
                    for x in range(-3, 6):
                        assert read((x, y)) == orig(x - (lap + 1), y - (lap + 1))

    run_plain_wall(rotate_cw=False)
    run_plain_wall(rotate_cw=True)
    print("  PASS: Eastbound A (X1 B X0) shifts by (-1, +1) per lap (plain ant, 3 laps).")
    print("  PASS: Southbound B (90 CW of X1 B X0) shifts by (+1, +1) = sigma_1 per lap (stationary!).")

# ==============================================================================
# TEST 2: Exact Phi_A(a, 0) integer & mod-4 formula + wake overhang + spills
# ==============================================================================
def test_2_exact_phi_A():
    print("\n=== TEST 2: EXACT Phi_A(a, 0) FORMULA, WAKE OVERHANG & CUT SPILLS ===")
    sgn = lambda ch: 1 if ch == "R" else -1
    # Check wake offsets and active rows for X_0..X_8
    for k in range(9):
        P, _, C0, wake = build_east_wall([f"X{k}"])
        w_off = [u for u in range(-2, P - 2) if wake(u % P)]
        assert w_off == [-2, -1, 2 * k, 2 * k + 3], f"Wake offsets failed for X{k}: {w_off}"
        y_ge0 = sum(C0(x, y) for x in range(P) for y in range(0, 3))
        y_m1 = [x for x in range(P) for _ in [0] if C0(x, -1)]
        assert y_ge0 == P
        assert y_m1 == [2 * k + 3, 2 * k + 4]

    # Check 200 random sequences for EXACT integer Phi_A(a, 0) and mod-4 formula
    rng = random.Random(2026)
    alphabet = ["B"] + [f"X{k}" for k in range(9)]
    for _ in range(200):
        seq = [rng.choice(alphabet) for _ in range(rng.randint(1, 6))]
        P, _, C0, wake = build_east_wall(seq)
        m = P // 2
        nX = sum(1 for p in seq if p != "B")
        nB = sum(1 for p in seq if p == "B")
        dA = 1 if seq[0] == "B" else -1

        # Compute exact sum x_r + k over X_k pieces in seq
        cx = 0
        sum_xr_k = 0
        sum_k = 0
        for p in seq:
            if p != "B":
                k = int(p[1:])
                sum_xr_k += cx + k
                sum_k += k
            cx += piece_width(p)

        # Direct computation of Phi_A(a, 0) from C0
        M = 2
        u_min = -M * P
        tot = 0
        for u in range(u_min - P, u_min):
            y_min = u // 2 + 1
            for y in range(y_min, 3):
                tot += C0(u - y, y)
        phi_exact = tot - M * m * 4 * nX - m * dA
        formula_exact = m + 4 * m * nX - 5 * nX - 2 * sum_xr_k
        assert phi_exact == formula_exact, f"Exact Phi_A failed for {seq}: {phi_exact} != {formula_exact}"
        assert phi_exact % 4 == (m - nX - 2 * sum_k) % 4
        assert phi_exact % 4 == (nB + 2 * nX - sum_k) % 4

    print("  PASS: X_0..X_8 wake offsets {-2, -1, 2k, 2k+3}, active y>=0 count = P, y=-1 count = 2.")
    print("  PASS: 200 random sequences match EXACT integer Phi_A(a,0) = m + 4*m*nX - 5*nX - 2*sum(x_r+k) and mod-4 law.")

# ==============================================================================
# TEST 3A: Tail-eating convex corner B -> B (m=1) + negative control
# ==============================================================================
def test_3A_tail_eating_B_convex():
    print("\n=== TEST 3A: TAIL-EATING CONVEX B -> B (m=1, EXACT INTEGER LAW + NEGATIVE CONTROL) ===")
    # On lap 0:
    #   Wall A (Eastbound B): black squares at (x, 0) for x <= 0
    #   Wall B (Southbound B): black squares at (1, y) for y <= 0
    #   Diagonal outside tail: black squares at (t + 2, t + 1) for t = 0..N_tail-1!
    def run_tail(N_tail, laps):
        board = {}
        for x in range(-200, 1):
            board[(x, 0)] = 1
        for y in range(-200, 1):
            board[(1, y)] = 1
        for t in range(N_tail):
            board[(t + 2, t + 1)] = 1

        def read(p):
            return board.get(p, 0)

        snap_before = None
        snap_after = None
        lap10_steps = None
        for t in range(laps):
            # Start far west on Wall A strictly inside previous lap's painted range:
            # (-100 + t) + t + 1 = -99 + 2t (odd, exact piece start parity!)
            sx, sy, sd = -100 + t, t, 1
            if t == 10:
                snap_before = {(x, y): read((x, y)) for x in range(-60, 60) for y in range(-60, 60)}
            ax, ay, ad = sx, sy, sd
            steps = []
            while ay > -100 + 3 * t and len(steps) < 5000:
                c = read((ax, ay))
                board[(ax, ay)] = 1 - c
                ch = "L" if c == 1 else "R"
                steps.append((ax, ay, ad, ch))
                ad = (ad + (3 if c == 1 else 1)) % 4
                ax += DX[ad]
                ay += DY[ad]
            if len(steps) >= 5000:
                return False, t, None, None, None
            # Verify clean exit on Wall B: last 16 turns must be (LRRL)*4
            if "".join(s[3] for s in steps[-16:]) != "LRRL" * 4:
                return False, t, None, None, None
            if t == 10:
                snap_after = {(x, y): read((x, y)) for x in range(-60, 60) for y in range(-60, 60)}
                lap10_steps = steps
        return True, laps, snap_before, snap_after, lap10_steps

    ok, _, sb, sa, st10 = run_tail(N_tail=40, laps=25)
    assert ok, "Tail-eating B->B failed!"
    # Check rigid (+1, +1) shift around corner (10, 10)
    for dx in range(-15, 16):
        for dy in range(-15, 16):
            assert sa[(10 + dx, 10 + dy)] == sb[(9 + dx, 9 + dy)]
    # Check exact diagonal-box conservation law on u in [-20, 40), v in [-30, 20)
    # Corner at (10, 10) => u = 20, v = 0.
    # Wall A enters at u_min = -20 (piece boundary: at y=10, x=-30, even!).
    # Wall B exits at v_max = +20 (piece boundary: at x=11, y=-9, check: on lap 0 piece start at (1, 0) -> v=1!
    # So piece boundaries on Wall B have v = 1 mod 2, e.g. v_max = 21!).
    u_min, u_max = -20, 44
    v_min, v_max = -50, 21
    lhs = sum(sa[((u + v) // 2, (u - v) // 2)] - sb[((u + v) // 2, (u - v) // 2)]
              for u in range(u_min, u_max) for v in range(v_min, v_max) if (u + v) % 2 == 0)
    sgn = lambda ch: 1 if ch == "R" else -1
    rhs = sum(sgn(ch) for x, y, _, ch in st10 if u_min <= x + y < u_max and v_min <= x - y < v_max)
    assert lhs == rhs
    # Find piece-boundary word w_0 from u=-20 (x=-30, y=10, d=E) to v=21 (x=11, y=-10, d=S)
    iA = next(i for i, (x, y, d, _) in enumerate(st10) if (x, y, d) == (-30, 10, 1))
    iB = next(i for i, (x, y, d, _) in enumerate(st10) if (x, y, d) == (11, -10, 2))
    w0 = "".join(s[3] for s in st10[iA:iB])
    exc = w0.count("R") - w0.count("L")
    # Formula: T_1 = exc - Phi_A(B, 0) - 1 = exc - 2!
    # Here the outside tail is eaten (-1 per lap), so T_1 = -1 and exc = +1!
    assert exc == 1 and lhs == 1  # Wait: lhs = bot_strip - top_strip = (+2 from wall A) - (+1 from outside tail) = +1!
    print(f"  PASS: Tail-eating B->B survived 25 laps; exact box LHS = RHS = {lhs}, word excess #R-#L = {exc:+d}, T_1 = {exc - 2} (mod 4 = {(exc-2)%4}).")

    # Negative control: short tail (N_tail = 8) breaks when tail runs out!
    # Lap 0 uses (1, 0) (Wall B); laps 1..8 eat the 8 tail squares (2,1)..(9,8); lap 9 fails!
    ok_neg, fail_lap, _, _, _ = run_tail(N_tail=8, laps=25)
    assert not ok_neg and fail_lap == 9, f"Expected fail at lap 9, got ok={ok_neg}, lap={fail_lap}"
    print(f"  PASS (Negative control): truncating tail to 8 squares breaks cleanly at lap {fail_lap}!")

# ==============================================================================
# TEST 3B & 3C: Concave corners E52 (X1)->E4 (B) and E4 (B)->E4 (B)
# ==============================================================================
def test_3BC_concave_corners():
    print("\n=== TEST 3B & 3C: CONCAVE E52 (X1)->E4 (B) [NON-WHITE WAKE] AND E4->E4 [WHITE WAKE] ===")
    # Derive & check exact concave conservation law for Eastbound A (stationary, shift (-1,+1)) -> Northbound B (eaten 2 cols/lap, shift (-1,-1))!
    # Under concave corner shift sigma_1 = (-1, +1) => (Delta u, Delta v) = (0, -2):
    #   C_m(u, v) = C_0(u, v + 2m) everywhere in Omega = {u_min <= u < u_max, v_min <= v < v_max}!
    #   Telescoping in v gives:
    #     LHS = sum_{u=u_min}^{u_max-1} sum_{v=v_max}^{v_max+2m-1} C_0(u, v)  (since v_min is in white outside!)
    #   And on lap t, ant enters u=u_min on Wall A (heading E) and exits u=u_max on Wall B?
    #   Wait: on Northbound Wall B (90 CCW of Eastbound: (x, y) -> (-y, x)):
    #     Wall B moves by (-1, -1) -> preserves v = x - y!
    #     Wall B travels North (+y), so u = x + y INCREASES along Wall B!
    #     So Wall B exits across u = u_max!!
    #   And on each lap t, heading changes East (1) -> North (0), so #R(w_t) - #L(w_t) == -1 (mod 4)!
    #   For B_wall = B^m (white wake, m=1):
    #     In the bottom strip v in [v_max, v_max+1], u in [u_min, u_max):
    #       - Wall A wake covers u in [u_min, u_A) (4 blacks per X_k in [u_i-2, u_{i+1}-3]!)
    #       - Corner trail covers u in [u_A, u_B) (T_1 blacks!)
    #       - Wall B active band (at u ~ -v_max, x = -t, y = v_max/2 + ...) has 2 blacks per 2 rows (B has 1 black per row, so 2 blacks in v in [v_max, v_max+1]!)
    #       Wait: Wall B is EATEN by 2 cols/lap => -2 blacks? Let's measure BOTH E52->E4 and E4->E4 directly!

    def build_top_wall(piece):
        raw = make_word(piece)
        for d0 in range(4):
            tr, (dx, dy, fd) = walk(raw, 0, 0, d0)
            if fd == d0 and dy == 0 and dx > 0:
                i = max(range(len(tr)), key=lambda idx: (tr[idx][1], -idx))
                rot = raw[i:] + raw[:i]
                d_rot = tr[i][2]
                P = dx
                break
        tr2, _ = walk(rot, 0, 0, d_rot)
        visits = Counter((px % P, py) for px, py, _, _ in tr2)
        t_east = (-1) % P
        def ideal0(x, y):
            if y > 0:
                return 0
            tot = 0
            cx, cy = x, y
            while cy <= 0:
                cx += t_east
                cy += 1
                if cy > 0:
                    break
                tot += visits[(cx % P, cy)]
            return tot % 2
        bd = {}
        patch = []
        cx, cy, cd = 0, 0, d_rot
        for step in range(len(rot) * 12):
            ch = rot[step % len(rot)]
            want = 1 if ch == "L" else 0
            if (cx, cy) not in bd:
                bd[(cx, cy)] = ideal0(cx, cy)
            if bd[(cx, cy)] != want:
                patch.append((cx, cy))
                bd[(cx, cy)] = want
            bd[(cx, cy)] ^= 1
            cd = (cd + (1 if ch == "R" else 3)) % 4
            cx += DX[cd]
            cy += DY[cd]
        return {"P": P, "rot": rot, "d0": d_rot, "ideal0": ideal0, "patch": patch}

    for label, pA, pB, pa, pb, flips, expected_T_mod4 in [
        ("E52(X1)->E4(B) concave", "X1", "B", 2, 1, {(1, 0)}, 1),
        ("E4(B)->E4(B) concave",   "B",  "B", 0, 1, {(1, 0)}, 1),  # Theorem 2 of reverse/PROOF.md: T_1 == 1 mod 4!
    ]:
        A = build_top_wall(pA)
        B = build_top_wall(pB)
        def clean_col(x, y):
            o1 = y
            xb, o2 = y, -x
            if o1 > 0 and o2 > 0:
                return 0
            if o2 > 0:
                return A["ideal0"](x - pa, y)
            if o1 > 0:
                return B["ideal0"](xb - pb, o2)
            if o1 >= o2:
                return A["ideal0"](x - pa, y)
            return B["ideal0"](xb - pb, o2)

        board = {}
        def read(p):
            if p not in board:
                board[p] = clean_col(p[0], p[1]) ^ (1 if p in flips else 0)
            return board[p]

        laps = 30
        sb = sa = st25 = None
        for n in range(laps):
            cx, cy = -n, n
            dist = 120 + (laps - n) * 16
            x_approx = cx - dist
            target = (pa - n) % A["P"]
            sx = x_approx - (x_approx - target) % A["P"]
            sy = n
            sd = A["d0"]
            if n == 25:
                sb = {(x, y): read((x, y)) for x in range(-100, 50) for y in range(-50, 100)}
            for dx_p, dy_p in A["patch"]:
                p = (sx + dx_p, sy + dy_p)
                board[p] = 1 - read(p)
            stop_y = cy + dist
            ax, ay, ad = sx, sy, sd
            steps = []
            step_cnt = 0
            while ay < stop_y:
                c = read((ax, ay))
                board[(ax, ay)] = 1 - c
                ch = "L" if c == 1 else "R"
                if n == 25:
                    steps.append((ax, ay, ad, ch))
                ad = (ad + (3 if c == 1 else 1)) % 4
                ax += DX[ad]
                ay += DY[ad]
                step_cnt += 1
                assert step_cnt < 150000, f"{label} lap {n} exceeded step cap!"
            if n == 25:
                sa = {(x, y): read((x, y)) for x in range(-100, 50) for y in range(-50, 100)}
                st25 = steps

        # Verify rigid (-1, +1) shift around corner (-25, 25)
        for dx in range(-20, 21):
            for dy in range(-20, 21):
                assert sa[(-25 + dx, 25 + dy)] == sb[(-24 + dx, 24 + dy)]

        # Diagonal box Omega = {u_min <= u < u_max, v_min <= v < v_max}
        # Note: corner is at (-25, 25) => u=0, v=-50.
        # Choose u_min = -40 (deep on A), u_max = +28 (deep on B), v_min = -90 (white outside), v_max = -20 (deep wake/trail)
        u_min, u_max = -40, 28
        v_min, v_max = -90, -20
        lhs = sum(sa[((u + v) // 2, (u - v) // 2)] - sb[((u + v) // 2, (u - v) // 2)]
                  for u in range(u_min, u_max) for v in range(v_min, v_max) if (u + v) % 2 == 0)
        sgn = lambda ch: 1 if ch == "R" else -1
        rhs = sum(sgn(ch) for x, y, _, ch in st25 if u_min <= x + y < u_max and v_min <= x - y < v_max)
        assert lhs == rhs
        # Read deep interior strip at v in {v_max, v_max+1}, u in [u_min, u_max)
        strip = [sb[((u + (v_max if (u + v_max) % 2 == 0 else v_max + 1)) // 2,
                     (u - (v_max if (u + v_max) % 2 == 0 else v_max + 1)) // 2)]
                 for u in range(u_min, u_max)]
        assert sum(strip) == lhs
        if pA == "B":
            T_trail = sum(strip)
            assert T_trail == 1 and T_trail % 4 == expected_T_mod4
            print(f"  PASS: {label}: LHS=RHS={lhs}, trail T_1 = {T_trail} (mod 4 = {T_trail % 4}, matches 1 mod 4!).")
        else:
            # For X1 -> B concave: clean Wall A wake has 4 blacks per 8 diagonals (0 mod 4)!
            # Find the exact piece-wake boundary of X1 (the shift where wake pattern is [1,1,0,0,1,0,0,1] -> [-2,-1,2,5]!)
            # Look at strip for u <= -16: find index where pattern matches X1's [x_i-2, x_i+5] = "##..#..#"!
            s_str = "".join("#" if b else "." for b in strip)
            # Every 8-block of X1 wake has 4 blacks (= 0 mod 4).
            # Check u_cut = piece boundary - 2 (where "##..#..#" starts!)
            starts = [u_min + idx for idx in range(len(s_str) - 8) if s_str[idx:idx+8] == "##..#..#"]
            last_clean_end = max(s for s in starts if s <= -16) + 8
            trail_part = strip[last_clean_end - u_min:]
            T_trail = sum(trail_part)
            assert T_trail % 4 == expected_T_mod4, f"Expected {expected_T_mod4}, got {T_trail%4} (T_trail={T_trail}, starts={starts}, last_end={last_clean_end})"
            print(f"  PASS: {label}: LHS=RHS={lhs}, clean X1 wake ends at u={last_clean_end}, trail T_1 = {T_trail} (mod 4 = {T_trail % 4}, matches 1 mod 4!).")

        # Negative control: flip 1 square at corner (-25, 25) on lap 25 and verify divergence
        bneg = dict(sb)
        bneg[(-25, 25)] ^= 1
        i0 = next(i for i, (x, y, _, _) in enumerate(st25) if -90 <= x <= 40 and -40 <= y <= 90)
        ax, ay, ad = st25[i0][0], st25[i0][1], st25[i0][2]
        div = False
        for i in range(i0, len(st25)):
            if (ax, ay) not in bneg:
                break
            c = bneg[(ax, ay)]
            bneg[(ax, ay)] = 1 - c
            if ("L" if c == 1 else "R") != st25[i][3]:
                div = True
                break
            ad = (ad + (3 if c == 1 else 1)) % 4
            ax += DX[ad]
            ay += DY[ad]
        assert div
        print(f"  PASS (Negative control): flipping 1 square at (-25, 25) breaks {label} immediately.")

# ==============================================================================
# TEST 4: Outermost Diagonal Theorem & Forced LRRRRL Breakthrough Motif
# ==============================================================================
def test_4_outermost_diagonal():
    print("\n=== TEST 4: OUTERMOST DIAGONAL THEOREM, FORCED LRRRRL MOTIF & DOMINO LAW ===")
    # 4A: Langton's ant from an all-white board -> 104-step highway!
    # Rotate the highway (if needed) so it advances in the (+2, +2) NE direction!
    def run_highway_test():
        # Start on all-white board at (0, 0) facing d0; find which d0 gives NE (+2, +2) highway!
        ne_d0 = None
        for d0 in range(4):
            bl = set()
            x = y = 0
            d = d0
            for _ in range(11000):
                if (x, y) in bl:
                    bl.remove((x, y))
                    d = (d + 3) % 4
                else:
                    bl.add((x, y))
                    d = (d + 1) % 4
                x += DX[d]
                y += DY[d]
            x1, y1 = x, y
            for _ in range(104):
                if (x, y) in bl:
                    bl.remove((x, y))
                    d = (d + 3) % 4
                else:
                    bl.add((x, y))
                    d = (d + 1) % 4
                x += DX[d]
                y += DY[d]
            if (x - x1, y - y1) == (2, 2):
                ne_d0 = d0
                break
        assert ne_d0 is not None

        # Now run from scratch with d0 = ne_d0 for 12000 steps, checking EVERY single increase of M = max(x + y)!
        bl = set()
        x = y = 0
        d = ne_d0
        I = (x + y + d) % 2
        steps = []
        M = -10**9
        breakthroughs = 0
        # Let's first record 12000 steps
        for t in range(12000):
            c = 1 if (x, y) in bl else 0
            ch = "L" if c == 1 else "R"
            steps.append((x, y, d, ch))
            if c == 1:
                bl.remove((x, y))
                d = (d + 3) % 4
            else:
                bl.add((x, y))
                d = (d + 1) % 4
            x += DX[d]
            y += DY[d]

        # Verify Outermost Diagonal Theorem at EVERY single breakthrough after step 10 (once M >= 2)!
        # Note: at step 0, (0,0) is white; let's track running M_sofar strictly!
        bl2 = set()
        M_cur = None
        # Find each time u = x+y strictly exceeds M_cur!
        # Wait: at the VERY FIRST step into u = M_cur + 1 (coming from u = M_cur):
        # Check that BEFORE that step, the previous step was on u = M_cur with turn 'L',
        # and the 6 steps starting at that 'L' are EXACTLY 'LRRRRL'!!
        # Wait: check step 0..3 first (initial seed on all-white):
        # Step 0: (0,0), u=0. Let's check ALL steps t >= 10 where u_t = M_cur + 1!
        u_max_seen = steps[0][0] + steps[0][1]
        for t in range(len(steps) - 6):
            sx, sy, sd, ch = steps[t]
            u = sx + sy
            if u > u_max_seen:
                # t is the VERY FIRST step ever with x+y > u_max_seen!
                # Our theorem applies whenever u_max_seen was ALREADY attained with parity I + 1 (true for all t >= 4)!
                if t >= 4:
                    assert u_max_seen % 2 == (I + 1) % 2, f"Parity of M failed at t={t}: M={u_max_seen}, I={I}"
                    assert u == u_max_seen + 1
                    # The step immediately before t (at t-1) must be on x+y = u_max_seen, heading E, turn L!
                    px, py, pd, pch = steps[t - 1]
                    assert px + py == u_max_seen and pd == 1 and pch == "L"
                    # And the 6-step turn word starting at t-1 MUST be 'LRRRRL'!
                    motif = "".join(steps[t - 1 + j][3] for j in range(6))
                    assert motif == "LRRRRL", f"Breakthrough motif at t={t} was {motif} != LRRRRL!"
                    # And the new max reached at t+1 is u_max_seen + 2!
                    assert steps[t + 1][0] + steps[t + 1][1] == u_max_seen + 2
                    breakthroughs += 1
                    # Advance u_max_seen to u_max_seen + 2!
                    u_max_seen = u_max_seen + 2
                else:
                    u_max_seen = u

        # Also check every step on a highway period (steps 11000..11104) where M jumps by +4 (two breakthroughs of +2!):
        assert breakthroughs > 15
        print(f"  PASS (4A - NE Langton Highway): verified {breakthroughs} consecutive frontier breakthroughs!")
        print(f"       ALL {breakthroughs} satisfied M == I+1 (mod 2), jumped M -> M+2, and executed EXACT forced motif 'LRRRRL'!")

        # 4B: Check Top-Row Domino Law on the NE highway (steps 0..12000)!
        y_max_seen = steps[0][1]
        domino_ok = 0
        for t in range(4, len(steps) - 2):
            sx, sy, sd, ch = steps[t]
            if sy > y_max_seen:
                # First visit to new top row sy = y_max_seen + 1:
                assert sd == 0 and ch == "R" and (sx + sy) % 2 == I
                assert steps[t + 1][0] == sx + 1 and steps[t + 1][1] == sy and steps[t + 1][2] == 1 and steps[t + 1][3] == "R"
                domino_ok += 1
                y_max_seen = sy
        assert domino_ok > 20
        print(f"  PASS (4B - Top-Row Domino Law): verified {domino_ok} consecutive new top rows; ALL started with parity-aligned 'RR' domino!")

        # 4C: Negative control — pre-place ONE black square on the outside at x+y = M+1 right ahead of a breakthrough!
        # Find the first highway breakthrough after t = 11000
        u_hi = max(s[0] + s[1] for s in steps[:11000])
        t_bt = next(t for t in range(11000, 11200) if steps[t][0] + steps[t][1] > u_hi)
        bt_sq = (steps[t_bt][0], steps[t_bt][1])  # This square is on u_hi + 1 and was white!
        # Re-run from scratch with `bt_sq` pre-painted BLACK!
        bl_neg = {bt_sq}
        x = y = 0
        d = ne_d0
        neg_steps = []
        for t in range(t_bt + 6):
            c = 1 if (x, y) in bl_neg else 0
            ch = "L" if c == 1 else "R"
            neg_steps.append((x, y, d, ch))
            if c == 1:
                bl_neg.remove((x, y))
                d = (d + 3) % 4
            else:
                bl_neg.add((x, y))
                d = (d + 1) % 4
            x += DX[d]
            y += DY[d]
        neg_motif = "".join(neg_steps[t_bt - 1 + j][3] for j in range(6))
        assert neg_motif != "LRRRRL" and neg_motif.startswith("LL")
        print(f"  PASS (4C - Negative control): placing 1 black square outside at {bt_sq} changes breakthrough motif from 'LRRRRL' to '{neg_motif}'!")

    run_highway_test()

# ==============================================================================
# TEST 3D: Convex corner V -> V (m=2) — conservation law + outermost diagonal + neg control
# ==============================================================================
def test_3D_V_convex():
    print("\n=== TEST 3D: CONVEX V -> V (m=2, CONSERVATION LAW + OUTERMOST DIAGONAL + NEG CONTROL) ===")
    V_word = "RRRRLRLLLLRRRRLRLLLLRLRRRRLLLLRL"
    for d0 in range(4):
        tr, (dx, dy, fd) = walk(V_word, 0, 0, d0)
        if fd == d0 and dy == 0 and dx < 0:
            i = max(range(len(tr)), key=lambda idx: (tr[idx][1], -idx))
            rot = V_word[i:] + V_word[:i]
            d_rot = tr[i][2]
            P = -dx
            break
    tr2, _ = walk(rot, 0, 0, d_rot)
    visits = Counter((px % P, py) for px, py, _, _ in tr2)
    def V_black(x, y):
        if y > 0:
            return 0
        tot = 0
        j = 1
        while y + 2 * j <= 0:
            tot += visits[((x + 2 * j) % P, y + 2 * j)]
            j += 1
        return tot % 2

    pa, pb = 1, 2
    flips = {(0, -4), (3, -5), (6, -4)}
    board = {}
    def read(p):
        if p not in board:
            x, y = p
            if y > 0 or x < 0:
                c = 0
            elif y >= -x:
                c = V_black(x - pa, y)
            else:
                c = V_black(y - pb, -x)
            board[p] = c ^ (1 if p in flips else 0)
        return board[p]

    laps = 28
    snap_24 = snap_26 = None
    steps_24_25 = []
    lap24_steps = []
    for n in range(laps):
        x = -2 * n + 160 + (laps - n) * 12
        x += (pa + 2 * n - x) % 4
        y = 2 * n
        d = d_rot
        stop = 2 * n - 160 - (laps - n) * 12
        if n == 24:
            snap_24 = {(xx, yy): read((xx, yy)) for xx in range(-110, 41) for yy in range(-40, 111)}
        want = {}
        px, py, pd = x, y, d
        for ii in range(20 * len(rot)):
            ch = rot[ii % len(rot)]
            w = 1 if ch == "L" else 0
            now = want.get((px, py))
            if now is None:
                want[(px, py)] = w
                now = w
                if ii < 8 * len(rot) and read((px, py)) != w:
                    board[(px, py)] = w
            want[(px, py)] = 1 - w
            pd = (pd + (1 if ch == "R" else 3)) % 4
            px += DX[pd]
            py += DY[pd]
        while y > stop:
            c = read((x, y))
            board[(x, y)] = 1 - c
            ch = "L" if c == 1 else "R"
            if n in (24, 25):
                steps_24_25.append((x, y, d, ch))
            if n == 24:
                lap24_steps.append((x, y, d, ch))
            d = (d + (3 if c == 1 else 1)) % 4
            x += DX[d]
            y += DY[d]
        if n == 25:
            snap_26 = {(xx, yy): read((xx, yy)) for xx in range(-110, 41) for yy in range(-40, 111)}

    # 1. Rigid (-4, +4) shift near corner (-48, 48)
    for dx in range(-20, 21):
        for dy in range(-20, 21):
            assert snap_26[(-48 + dx - 4, 48 + dy + 4)] == snap_24[(-48 + dx, 48 + dy)]
    # 2. Exact box conservation law & trail mod 4
    x0, x1, y0, y1 = -90, -8, 16, 90
    lhs = sum(snap_26[(x, y)] - snap_24[(x, y)] for x in range(x0, x1 + 1) for y in range(y0, y1 + 1))
    sgn = lambda ch: 1 if ch == "R" else -1
    rhs = sum(sgn(ch) for x, y, _, ch in steps_24_25 if x0 <= x <= x1 and y0 <= y <= y1)
    assert lhs == rhs
    T_2 = sum(1 for y in range(16, 20) for x in range(-36, -6) if snap_24[(x, y)] == 1)
    assert T_2 == 14 and T_2 % 4 == 2
    # 3. Outermost NW diagonal (w = y - x) check on lap 24!
    #    Before lap 24, max w among black squares near corner is 91 (rel -5).
    #    During lap 24, M jumps 91 -> 93 -> 95 (two breakthroughs of +2, BOTH via exact LRRRRL!).
    w_before = max(yy - xx for (xx, yy), v in snap_24.items() if v == 1 and -70 <= xx <= -20 and 20 <= yy <= 70)
    assert w_before == 91
    I_V = (lap24_steps[0][0] + lap24_steps[0][1] + lap24_steps[0][2]) % 2
    assert w_before % 2 == I_V  # For NW (y-x, d=N=0), (x+y+0) == (y-x) == I_V mod 2!
    w_cur = w_before
    bt_motifs = []
    for i in range(1, len(lap24_steps) - 6):
        w_val = lap24_steps[i][1] - lap24_steps[i][0]
        if w_val > w_cur:
            motif = "".join(lap24_steps[i - 1 + j][3] for j in range(6))
            bt_motifs.append((w_cur, w_cur + 2, motif))
            assert motif == "LRRRRL"
            w_cur += 2
    assert len(bt_motifs) == 2 and w_cur == 95
    # Verify |S_24| = 3 on w = 95, all visited ONCE heading N with turn R!
    s24 = [(sx, sy, sd, ch) for (sx, sy, sd, ch) in lap24_steps if sy - sx == 95]
    assert len(s24) == 3 and all(sd == 0 and ch == "R" for _, _, sd, ch in s24)
    print(f"  PASS: V->V convex m=2: LHS=RHS={lhs}, T_2={T_2} (== 2 mod 4).")
    print(f"  PASS: V->V NW frontier jumped 91->93->95 via exact 'LRRRRL' twice; |S_24| = {len(s24)} >= 2, all (N, R)!")

    # 4. Negative control: flip 1 square near corner (-48, 46) on lap 24 -> diverges!
    bneg = dict(snap_24)
    bneg[(-48, 46)] ^= 1
    i0 = next(i for i, (x, y, _, _) in enumerate(lap24_steps) if -100 <= x <= 30 and -30 <= y <= 100)
    ax, ay, ad = lap24_steps[i0][0], lap24_steps[i0][1], lap24_steps[i0][2]
    div = False
    for i in range(i0, len(lap24_steps)):
        if (ax, ay) not in bneg:
            break
        c = bneg[(ax, ay)]
        bneg[(ax, ay)] = 1 - c
        if ("L" if c == 1 else "R") != lap24_steps[i][3]:
            div = True
            break
        ad = (ad + (3 if c == 1 else 1)) % 4
        ax += DX[ad]
        ay += DY[ad]
    assert div
    print("  PASS (Negative control): flipping 1 square at (-48, 46) breaks V->V convex immediately.")

def main():
    test_1_shifts()
    test_2_exact_phi_A()
    test_3A_tail_eating_B_convex()
    test_3BC_concave_corners()
    test_3D_V_convex()
    test_4_outermost_diagonal()
    print("\nALL TESTS PASSED!")

if __name__ == "__main__":
    main()
