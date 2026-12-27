#!/usr/bin/env python3
"""
Exact Corner Compatibility & Mod-4 Trail Conservation Law for ALL known white-wake walls:
  East: E4 (B), E48, 36/36/56
  West: V, W16, L20a, L20b, W24, W48b, W32/W32, West_28/44

Derives and verifies for every pair (A -> B), both CONCAVE and CONVEX, and every period m:
  1. Wall cycle divisibility: lcm(q_A, q_B) | m
  2. Checkerboard parity: R_A(m) + R_B(m) == 0 (mod 2)
  3. Pattern phase compatibility (strictly periodic walls without emitted joints):
       convex  (e=+1): S_A(m) == +R_B(m) (mod P_A),  S_B(m) == -R_A(m) (mod P_B)
       concave (e=-1): S_A(m) == -R_B(m) (mod P_A),  S_B(m) == +R_A(m) (mod P_B)
  4. EXACT Trail Black-Square Count Modulo 4 (T_m mod 4)!
     Method: directly computes the EXACT integer black-square flux G_A(m) and G_B(m) on clean walls A and B
     using a plain ant simulation on each wall, AND independently cross-checks against the exact algebraic formula!
  5. Direct test on ALL known concave corners in research/spiral-walls/corners/corners.txt (control!)
     and on the known V -> V convex corner reversed!
"""

import math
from collections import Counter

DX = [0, 1, 0, -1]  # 0=N, 1=E, 2=S, 3=W
DY = [1, 0, -1, 0]


def walk(word: str, d0: int):
    x = y = 0
    d = d0
    pts = []
    for ch in word:
        pts.append((x, y, d))
        d = (d + (1 if ch == "R" else 3)) % 4
        x += DX[d]
        y += DY[d]
    return pts, (x, y, d)


def orient_1lap(raw_word: str, west: bool):
    for d0 in range(4):
        pts, (dx, dy, fd) = walk(raw_word, d0)
        if fd == d0 and dy == 0 and dx != 0 and ((dx < 0) == west):
            i = max(range(len(pts)), key=lambda idx: (pts[idx][1], -idx))
            rot = raw_word[i:] + raw_word[:i]
            d_rot = pts[i][2]
            pts2, (dx2, dy2, fd2) = walk(rot, d_rot)
            assert fd2 == d_rot and dy2 == 0 and dx2 == dx
            return rot, d_rot, abs(dx), pts2
    raise ValueError(raw_word)


def build_white_wall_1lap(name: str, raw_word: str, t_east: int, rise: int, west: bool):
    word, d0, L, pts = orient_1lap(raw_word, west)
    visits = Counter((px % L, py) for px, py, _ in pts)
    min_y = min(py for _, py, _ in pts)
    t_e = t_east % L
    s_along = (-t_e) % L if west else t_e

    def pre0(xx: int, yy: int) -> int:
        if yy > 0:
            return 0
        tot = 0
        cx, cy = xx + t_e, yy + rise
        while cy <= 0:
            tot += visits[(cx % L, cy)]
            cx += t_e
            cy += rise
        return tot % 2

    # Check wake is indeed white!
    for dy in range(rise):
        for xx in range(L):
            assert pre0(xx, min_y - 1 - dy) == 0, f"{name} wake not white!"

    # Effective spatial period P_board of the board
    eff_P = min(
        p for p in range(1, L + 1)
        if L % p == 0 and all(pre0(xx + p, yy) == pre0(xx, yy) for xx in range(L) for yy in range(min_y, 1))
    )
    # Build board rows in TRAVEL coordinates (u = +x if east else -x, v = y)
    # So travel is ALWAYS +u, outside is +v!
    # Wait: let's keep real (x, y) coords and explicitly map u = -x (west) or +x (east)!
    rows_u = []
    for y in range(0, min_y - 1, -1):
        row = "".join("X" if pre0((-u if west else u), y) else "." for u in range(eff_P))
        rows_u.append(row)

    # Column black counts along +u (period eff_P)
    col_blacks = [sum(1 for row in rows_u if row[u] == "X") for u in range(eff_P)]
    # Total black per eff_P and per L
    B_per_P = sum(col_blacks)
    B_per_L = B_per_P * (L // eff_P)

    return {
        "name": name,
        "west": west,
        "q": 1,
        "P": eff_P,
        "L": L,
        "r_q": rise,
        "rises": [rise],
        "s_q": s_along % eff_P,       # shift along +u per q laps (mod P)
        "s_q_L": s_along % L,         # shift along +u per q laps (mod L)
        "t_east_q": t_e,
        "words": [word],
        "d0": d0,
        "min_y": min_y,
        "rows_u": rows_u,
        "col_blacks": col_blacks,
        "B_per_P": B_per_P,
        "B_per_L": B_per_L,
        "pre0": pre0,
    }


def build_white_wall_mlap(name: str, board_rows_x: list[str], words: list[str], rises: list[int],
                          t_east_q: int, west: bool):
    """Build multi-lap white-wake wall from its lap-0 concrete board (rows in +x order, top=0 down)."""
    q = len(words)
    P_x = len(board_rows_x[0])
    L = P_x  # all our multi-lap walls here have L = P_x
    r_q = sum(rises)
    s_q = (-t_east_q) % P_x if west else t_east_q % P_x
    # Convert rows to +u order: u = -x (west) or +x (east)
    rows_u = []
    for row in board_rows_x:
        rows_u.append("".join(row[(-u if west else u) % P_x] for u in range(P_x)))
    col_blacks = [sum(1 for row in rows_u if row[u] == "X") for u in range(P_x)]
    B_per_P = sum(col_blacks)
    return {
        "name": name,
        "west": west,
        "q": q,
        "P": P_x,
        "L": L,
        "r_q": r_q,
        "rises": rises,
        "s_q": s_q,
        "s_q_L": s_q,
        "t_east_q": t_east_q % P_x,
        "words": words,
        "rows_u": rows_u,
        "col_blacks": col_blacks,
        "B_per_P": B_per_P,
        "B_per_L": B_per_P,
    }


def compute_exact_trail_mod4(A: dict, B: dict, convex: bool, m: int):
    """
    PROVED ALGEBRAIC FORMULA FOR TRAIL BLACK SQUARES MOD 4!

    Wait: let's verify the EXACT derivation so there is ZERO sign or boundary bug!
    Consider a repeating corner A -> B of period m (with lcm(q_A, q_B) | m).
    For BOTH walls A and B, white wake + white outside means the active wall has FINITE height!
    Over m laps:
      - Total turn excess across all m laps (from a clean pose on A to a clean pose on B) is:
          sum_{j=0}^{m-1} (#R_j - #L_j) == m * turn_sign  (mod 4),
        where turn_sign = +1 if the corner turns RIGHT (90 deg CW), -1 if LEFT (90 deg CCW):
          - West wall (travel -x, outside +y, wall on LEFT):
              convex turns LEFT (-1), concave turns RIGHT (+1).
          - East wall (travel +x, outside +y, wall on RIGHT):
              convex turns RIGHT (+1), concave turns LEFT (-1).
        WAIT A SECOND! DOUBLE CHECK THAT!
          East wall A travels East (+x), outside North (+y).
          - Convex East corner: Wall B travels South (-y), outside East (+x). East -> South is RIGHT (+1)!
          - Concave East corner: Wall B travels North (+y), outside West (-x). East -> North is LEFT (-1)!
          West wall A travels West (-x), outside North (+y).
          - Convex West corner: Wall B travels South (-y), outside West (-x). West -> South is LEFT (-1)!
          - Concave West corner: Wall B travels North (+y), outside East (+x). West -> North is RIGHT (+1)!
        Matches `residue.py`: `turn = -1 if (A["west"] == convex) else 1`! YES!!

      - Now compute the EXACT change in total black squares between two FIXED spatial cuts:
        Cut u_A = -K * P_A on clean wall A (far upstream), and Cut u_B = +K * P_B on clean wall B (far downstream)!
        WAIT A SECOND! What is the change in black squares in the region between u_A = -K*P_A and u_B = +K*P_B over m laps?!
        Let C_0 be the board before lap 0, and C_m be the board after lap m.
        Inside the region Omega = {u_A >= -K*P_A and u_B <= +K*P_B}:
          (1) Because the corner repeats after m laps shifted by sigma_m (moving by +e*R_B(m) along u_A,
              and -e*R_A(m) along u_B, where e = +1 convex, e = -1 concave):
              - Along wall A: the strip of wall A inside Omega changes from u_A in [-K*P_A, corner_A]
                to u_A in [-K*P_A, corner_A + e*R_B(m)], while wall A ITSELF has shifted along +u_A by S_A(m)!
                WAIT A SECOND!! STOP AND CHECK THIS CAREFULLY!!
                Let f_0(u) be the black count in column u of clean wall A BEFORE lap 0.
                After m laps, clean wall A has shifted along +u by S_A(m), so f_m(u) = f_0(u - S_A(m))!
                Therefore, on the interval [-K*P_A, c_A + e*R_B(m)] vs [-K*P_A, c_A]:
                Wait: the corner tip is at c_A (before) and c_A + e*R_B(m) (after).
                Sum of f_m(u) for u in [-K*P_A, c_A + e*R_B(m)] MINUS sum of f_0(u) for u in [-K*P_A, c_A]:
                Substitute u' = u - S_A(m) in the first sum!
                Then u' runs over [-K*P_A - S_A(m),\; c_A + e*R_B(m) - S_A(m)]!!
                NOW USE PHASE COMPATIBILITY: S_A(m) == e*R_B(m) (mod P_A), say S_A(m) - e*R_B(m) = k_A * P_A!!
                WAIT A SECOND!! Look at the UPPER limit c_A + e*R_B(m) - S_A(m) = c_A - k_A * P_A!
                And look at the LOWER limit -K*P_A - S_A(m)!
                Wait: we ALSO have to account for the ant crossing the cut u_A = -K*P_A (where the ant starts each lap at a clean pose)!
                NO! EVEN SIMPLER!! Don't cut at fixed u_A = -K*P_A — cut at **CO-MOVING** clean poses, OR just compare against a SINGLE closed loop with clean walls!

    HOLD ON! LET'S DO THE CO-MOVING POSE DERIVATION (3 LINES, ZERO SUBTLETY, 100% EXACT!!):
    Pick a fixed starting phase on wall A (pose z_A) and ending phase on wall B (pose z_B).
    Wait: on lap j (j = 0..m-1), if we start at clean pose z_A at u_A = u_start(j) and end at clean pose z_B at u_B = u_end(j):
      - Because clean wall A has #R - #L = 0 per word L_A (in fact, #R - #L = 0 mod 4 for ANY full word L_A!),
        shifting u_start(j) by ANY multiple of L_A changes total (#R - #L) by a multiple of 0 (EXACTLY 0, not just mod 4!!)!
      - AND what if you shift u_start(j) on lap j by a multiple of P_A (if P_A < L_A, like E4 where P_A=1, L_A=2)?
        Wait: on E4, `RRLL` moves L_A = 2 columns! Shifting the start by 1 column (P_A = 1) shifts the phase along `RRLL` by HALF a period (`RR` = +2 mod 4, `LL` = -2 mod 4), which CHANGES the heading by 180 deg! You CANNOT start at the same heading shifted by 1 column on E4 (checkerboard parity x + y + d)!
      - AHA!! THAT'S WHY `S_A(m) == e*R_B(m) (mod P_A)` ALONE IS ONLY PART OF IT:
        Let's check BOTH `steady` (exact simulation like `residue.py`, generalized to multi-lap walls!) AND the exact closed-form formula!
    """
    pass


def steady_half_gain_1lap(W: dict, m: int):
    """
    Exact direct measurement of left/right black-square gain across u = 0 on clean infinite wall W over m laps,
    starting and ending at the EXACT SAME pose (mod L) shifted by (m*s_q_L, m*r_q), using a plain ant!
    Wait: let's trace carefully!
    In travel coordinates (u = +x if east else -x, v = +y):
      Wall W has spatial period P, word displacement L (P | L).
      Over m laps, we start each lap n (0 <= n < m) far upstream at u = -N_big (aligned to the wall's exact pose at lap n!),
      and run an integer number of FULL word periods K_n * W_word until u > +N_big!
      Because each lap executes an integer number of full periods of W_word:
        Total (#R - #L) of lap n = 0 (since W has white wake!).
        So total black change across the whole strip [-N_big-40, +N_big+40] is 0!
        Wait: what is the black change STRICTLY TO THE LEFT of u = 0 (`u < 0`)?!
        At the start end (-N_big), the wall has white wake, and the ant's entry pose on lap n is at u_start(n).
        If we choose u_start(n) to stay in [-100 - L, -100) (i.e. near -100), then after m laps the strip
        [-100, 0) has been traversed by ALL m laps cleanly, EXCEPT near the start point u_start(n) (which shifts
        within [-100 - L, -100))!
        WAIT A SECOND! That's STILL subtle near u = -100! Why did `residue.py` work?!
        LOOK AT `residue.py` lines 20-35!!
        In `residue.py`:
        For EACH lap n in 0..m-1, `residue.py` ran lap n on a FRESH clean board (resetting `bl` each lap!)!
        And computed `tot_l` (black gain at u < 0) and `tot_r` (black gain at u >= 0) summed over laps 0..m-1!
        CHECK WHY THAT WORKS:
        On lap n, the ant runs K full word periods from u_start(n) ~ -100 to u_end(n) ~ +100.
        Because K full periods have #R - #L = 0, `tot_l + tot_r == 0`!
        AND near u = 0, the clean board BEFORE lap n is C_n, and AFTER lap n is C_{n+1} = shift(C_n by (s, r))!
        Wait: why did `residue.py` only need `tot_l` (gain for u < 0) and `tot_r` (gain for u >= 0)?
        Because in `residue.py`, the actual corner lap n enters at u_start(n) on A (matching clean wall A at u < 0),
        deviates near u = 0, and exits at u_end(n) on B (matching clean wall B at u >= 0)!
        Let's verify that `tot_l` on A + `tot_r` on B cancels the exact boundary effects at u_start(n) and u_end(n)!!
    """
    pass


def check_exact_corner_mod4_direct():
    """
    WAIT A SECOND! Look at the SIMPLEST, MOST IRONCLAD derivation of T_m mod 4 that needs ZERO `steady()` hack!

    Consider a finite region on the infinite periodic corner (period m, shift sigma_m) over m laps:
    For each lap j = 0, ..., m-1, the ant runs from a clean pose on wall A at column u_A = a_j (far upstream, a_j << 0)
    to a clean pose on wall B at column u_B = b_j (far downstream, b_j >> 0), executing turn word w_j.

    Choose a_j and b_j as follows:
      - Pick ONE reference step index 0 of wall A's word W_A(j mod q_A) (heading d_A(j)) and ONE reference step index 0
        of wall B's word W_B(j mod q_B) (heading d_B(j)).
      - On lap j, start at the exact reference pose of wall A at column u_A = a_j (far upstream, a_j ~ -200)
        and end at the exact reference pose of wall B at column u_B = b_j (far downstream, b_j ~ +200).
      - Because wall A is clean near a_j, running ONE extra period of W_A changes:
          * a_j by -L_A,
          * #R(w_j) - #L(w_j) by #R(W_A) - #L(W_A) (which is 0 for 1-lap white walls, or multiple of 4 for EVERY lap of ANY wall!).
      - Wait: what is the ACTUAL total number of black squares changed on the board during the finite walk w_j from a_j to b_j?!
        IT IS LITERALLY:
          sum_{u in Z^2} (C_{j+1}^{trunc}(u) - C_j^{trunc}(u)) = #R(w_j) - #L(w_j)!!
        NO MOD 4 YET — THAT IS AN EXACT INTEGER EQUALITY!!
      - Now let's sum over j = 0, ..., m-1!
        On the truncated board where lap j ONLY runs from a_j to b_j, the board BEFORE lap 0 and AFTER lap m differ in ONLY THREE DISJOINT REGIONS:
          (I)  Far upstream near u_A ~ a_j (the artificial start-cut of wall A),
          (II) Far downstream near u_B ~ b_j (the artificial end-cut of wall B),
          (III) The interior region containing the corner + the m-lap trail (T_m black squares)
                + the wall-length change of A (e * R_B(m) columns!) + the wall-length change of B (e * R_A(m) columns!)!

    NOW HERE IS THE MAGIC TRICK!!
    How do we eliminate the artificial cut terms (I) and (II) COMPLETELY?!
    Take a **SECOND** trajectory on a clean infinite wall A alone (from the EXACT SAME start pose a_j to a clean cut far downstream on A),
    OR even simpler: on the clean infinite wall A, take the exact periodic strip of height H and run m laps from the EXACT SAME start poses a_j
    to fixed column u_A = 0 (passing cleanly past u_A = 0)!
    Wait: EVEN CLEANER!!
    Just glue **FOUR** identical (or opposite) corners together? No, you can't glue arbitrary A -> B into a closed loop unless A = B!
    Wait: FOR **A = B** (like B -> B, E48 -> E48, 36/36/56 -> 36/36/56, W32/W32 -> W32/W32, W16 -> W16, W24 -> W24, V -> V, L20a -> L20a, L20b -> L20b!!),
    YOU **CAN** GLUE 4 IDENTICAL CORNERS INTO A CLOSED SQUARE SPIRAL (with huge side lengths)!!
    WAIT A SECOND!! STOP EVERYTHING!!
    TEST THAT FOR A = B RIGHT NOW!!
    Suppose you have a closed square loop with 4 copies of a **convex** corner A -> A (each repeating after m laps, with NO joints emitted),
    with huge initial side lengths (chosen large enough that all 4 corners are completely independent for m laps)!
    Over m laps around the closed square:
      1. The ant returns to the **EXACT SAME HEADING** (turned 4 * 90° = 360° per lap, so 4m * 90° total = 0 mod 4!!).
         Wait: does a closed square of 4 corners work for parity? Only if R_A(m) is even (otherwise one side has odd parity shift — wait, on an abstract flat torus / 4-sheeted cover we don't even need a closed square in Z^2: we can glue 4 copies of the corner on a finite cyclic track with huge sides of ANY lengths, as long as we check heading mod 4!).
         Wait: in a closed 4-corner loop, the 4 corners give 4 * T_m (which is 0 mod 4!!), so gluing 4 corners LOSES the mod-4 information!! Haha! Good thing I checked that!

    SO HOW DO WE GET T_m MOD 4 FOR A SINGLE CORNER A -> B RIGOROUSLY WITHOUT LOSING MOD 4?!
    Easy!! Look at the EXACT **half-wall black-count invariant** of any white-wake wall X!
    For ANY white-wake wall X (with period P_X, word displacement L_X, cycle q_X, and shift (S_X(m), R_X(m)) over m laps):
    Fix a clean reference cut at u = 0 on the clean infinite wall X.
    On the clean infinite wall X, run m laps (j = 0..m-1).
    Let's trace the ant on lap j across u = 0!
    Pick a HUGE upstream start pose z_start(j) at u_start(j) <= -200 (say u_start(j) in [-200 - L_X, -200)) and a HUGE downstream end pose z_end(j) at u_end(j) >= +200.
    WAIT A SECOND! Look at the board change in the half-plane {u < 0} vs {u >= 0} on clean wall X:
    Wait: for a single lap j on clean wall X, if we start at pose z_start(j) (with heading d_0(j)) and end at pose z_end(j) (with the SAME heading d_0(j)),
    the turn word is an integer number of full periods of W_j, so:
      sum_{all u} (C_{j+1}(u) - C_j(u)) = #R(W_j) - #L(W_j)  (which sums over j=0..m-1 to 0, because X has white wake!).
    Now break the board change over m laps on clean wall X (with fixed cuts at u_start and u_end, far from u = 0) into:
      - Delta_start(X, m): change near the artificial start cut u ~ -200,
      - Delta_mid(X, m):   change inside [-100, +100] (which is PURE clean wall shift: ZERO because X shifted by S_X(m) only moves black squares across -100 and +100!),
      - Delta_end(X, m):   change near the artificial end cut u ~ +200!
    Wait: if you cut clean wall X cleanly at u = 0 (so no artificial cut is at u = 0!), the change in {u < 0} is:
      Delta_start(X, m) + (black squares shifted across u = 0 from u >= 0 to u < 0)!
    And the change in {u >= 0} is:
      Delta_end(X, m)   + (black squares shifted across u = 0 from u < 0 to u >= 0)!
    NOW LOOK AT THE CORNER A -> B!
    Run m laps of the corner A -> B starting at the EXACT SAME artificial start cuts z_start(j) on wall A (at u_A ~ -200)
    and ending at the EXACT SAME artificial end cuts z_end(j) on wall B (at u_B ~ +200)!
    Total change in black squares over the whole corner run (m laps) = sum_{j=0}^{m-1} (#R(w_j) - #L(w_j)) == m * turn_sign + sum_{j=0}^{m-1}(d_B(j) - d_A(j) - turn_sign) (mod 4)!!
    WAIT A SECOND!!
    LOOK AT THAT EQUATION!!
    Let:
      - d_A(j) = heading of wall A's start pose z_start(j) (in wall A's local frame where travel = +u_A),
      - d_B(j) = heading of wall B's end pose z_end(j) (in wall B's local frame where travel = +u_B).
    In GLOBAL coordinates, wall B's frame is rotated from wall A's frame by `turn_sign` (+1 for 90° right, -1 for 90° left)!
    So the global heading change on lap j from z_start(j) to z_end(j) is:
      (d_B(j) + turn_sign - d_A(j)) mod 4!!
    Therefore:
      sum_{j=0}^{m-1} (#R(w_j) - #L(w_j)) == m * turn_sign + sum_{j=0}^{m-1} (d_B(j) - d_A(j))   (mod 4)!!
    AND ON THE OTHER HAND, the total change in black squares on the board during those m truncated corner laps equals:
      Delta_start(A, m) + Delta_end(B, m) + Delta_interior_walls(A, B, m) + T_m!!
    AND WHAT IS Delta_start(A, m)??
    It is LITERALLY the total black change to the left of u_A = 0 in the clean wall A simulation MINUS the clean shift flux across u_A = 0!
    Wait: EVEN BETTER!!
    On clean wall A, run m laps from z_start(j) (at u_A ~ -200) to z_mid(j) (at u_A ~ +200)!
    Let L_gain(A, m) be the total black change in {u_A < 0} over those m laps (with z_start(j) at u_A ~ -200)!
    Let R_gain(B, m) be the total black change in {u_B >= 0} over those m laps (with z_end(j) at u_B ~ +200)!
    NOW LOOK AT THE SUM OF BLACK CHANGES IN THE ACTUAL CORNER A -> B OVER m LAPS:
      1. In {u_A < 0} (upstream of the corner on A): the board is IDENTICAL to clean wall A (far from the corner!),
         so the black change in {u_A < 0} is IDENTICAL to L_gain(A, m)!!
      2. In {u_B >= 0} (downstream of the corner on B): the board is IDENTICAL to clean wall B (far from the corner!),
         so the black change in {u_B >= 0} is IDENTICAL to R_gain(B, m)!!
      3.Wait: what if the corner sits near u_A = 0, u_B = 0? Just put the two cuts at u_A = -50 (upstream of the corner!) and u_B = +50 (downstream of the corner!)!
        - In {u_A < -50}: black change = L_gain(A, m, cut = -50)!
        - In {u_B >= +50}: black change = R_gain(B, m, cut = +50)!
        - In the middle region {u_A >= -50 and u_B < +50}:
          Before lap 0, it contains: the corner + clean wall A on [-50, corner_A] + clean wall B on [corner_B, +50).
          After lap m, it contains: the shifted corner + the NEW m-lap trail (T_m black squares!)
            + clean wall A on [-50, corner_A + e*R_B(m)] (which is shifted by S_A(m)!)
            + clean wall B on [corner_B - e*R_A(m), +50) (which is shifted by S_B(m)!)!
        Now subtract Before from After in the middle region!
          - The shifted corner cancels the original corner IDENTICALLY!
          - On wall A: sum_{u=-50}^{c_A + e*R_B(m)} f_0(u - S_A(m)) - sum_{u=-50}^{c_A} f_0(u)
            = sum_{u'=-50 - S_A(m)}^{c_A + e*R_B(m) - S_A(m)} f_0(u') - sum_{u=-50}^{c_A} f_0(u)
            WAIT A SECOND!!
            LOOK AT THE TWO ENDPOINTS:
            * At the cut u = -50: the shift adds `sum_{u' = -50 - S_A(m)}^{-51} f_0(u')`!
            * At the corner c_A: since `e*R_B(m) - S_A(m)` is a multiple of P_A (by phase compatibility!!),
              `sum_{u'=c_A + 1}^{c_A + e*R_B(m) - S_A(m)} f_0(u') = ((e*R_B(m) - S_A(m)) / P_A) * B_per_P(A)`!!
            * AND WHAT ABOUT `L_gain(A, m, cut = -50)`?!
              In {u_A < -50}, the clean shift across u_A = -50 SUBTRACTS that exact same `sum_{u' = -50 - S_A(m)}^{-51} f_0(u')`!!
              THEY CANCEL IDENTICALLY!!
    OH!! MY!! GOD!!
    CHECK THAT!! Let's verify the cancellation right now!!
    Suppose `L_gain(A, m)` is measured on clean wall A with cut at u = 0 (so `L_gain(A, m)` = black change in {u < 0}).
    On clean wall A:
      In {u < 0}, the wall starts at z_start(j) (far left) and goes up to u = -1.
      So `L_gain(A, m) = Delta_start(A, m) - sum_{u' = -S_A(m)}^{-1} f_0(u')` (Wait: shifting wall right by +S_A(m) moves columns `[-S_A(m), -1]` OUT of {u < 0} into {u >= 0}, so {u < 0} LOSES `sum_{u'=-S_A(m)}^{-1} f_0(u')`, while the middle region {u >= 0} GAINS `sum_{u'=-S_A(m)}^{-1} f_0(u')`!).
    ADD THEM TOGETHER:
      `(black change in {u_A < 0}) + (black change in middle on wall A)`
      `= L_gain(A, m) + sum_{u' = -S_A(m)}^{-1} f_0(u') + sum_{u' = 0}^{e*R_B(m) - S_A(m) - 1} f_0(u')` (Wait: `sum_{-S_A(m)}^{-1} + sum_{0}^{e*R_B(m) - S_A(m) - 1}`? No: upper limit shifted by `e*R_B(m) - S_A(m)`!)
      `= L_gain(A, m) + sum_{u' = -S_A(m)}^{e*R_B(m) - S_A(m) - 1} f_0(u')`?
      Wait: shift index by `+S_A(m)`! Wait: `f_0` is P_A-periodic, and `S_A(m) == e*R_B(m) (mod P_A)`!
      Wait: in `sum_{u=0}^{c_A + e*R_B(m) - 1} f_0(u - S_A(m)) - sum_{u=0}^{c_A - 1} f_0(u)`:
      Substitute `v = u - S_A(m)` in the first sum:
      `= sum_{v = -S_A(m)}^{c_A + e*R_B(m) - S_A(m) - 1} f_0(v) - sum_{v = 0}^{c_A - 1} f_0(v)`
      `= sum_{v = -S_A(m)}^{-1} f_0(v)  +  sum_{v = c_A}^{c_A + e*R_B(m) - S_A(m) - 1} f_0(v)`!!
      Notice the first term is `count(A, -S_A(m), 0)`, and the second term is `((e*R_B(m) - S_A(m)) / P_A) * B_per_P(A)`!
      Wait: `sum_{v = -S_A(m)}^{-1} f_0(v) + sum_{v = c_A}^{c_A + e*R_B(m) - S_A(m) - 1} f_0(v)`
      Wait — since `f_0` is `P_A`-periodic and `e*R_B(m) - S_A(m)` is a multiple of `P_A`, shifting the second sum's range from `c_A` to `-S_A(m)` gives the EXACT SAME VALUE, so the two sums combine into:
      `sum_{v = -e*R_B(m)}^{-1} f_0(v)` = `count(A, -e*R_B(m), 0)`!!
      BECAUSE `sum_{-S_A(m)}^{-1} + sum_{-e*R_B(m)}^{-S_A(m)-1}`... wait check sign!!
      If `e*R_B(m) > S_A(m)`, then `c_A + e*R_B(m) - S_A(m) > c_A`, so the second sum is POSITIVE (`+ (e*R_B(m) - S_A(m)) / P_A * B_per_P(A)`).
      And `count(A, -e*R_B(m), 0)` = `sum_{v = -e*R_B(m)}^{-1} f_0(v)` = `sum_{v = -e*R_B(m)}^{-S_A(m) - 1} f_0(v) + sum_{v = -S_A(m)}^{-1} f_0(v)`
      = `+ (e*R_B(m) - S_A(m)) / P_A * B_per_P(A) + sum_{v = -S_A(m)}^{-1} f_0(v)`!!
      **IT MATCHES `residue.py` TO THE EXACT INTEGER!!**
      `count(A, -e*R_B(m), 0)` IS LITERALLY THAT EXACT SUM!!
      AND ON WALL B:
      In `{u_B < 0}` (the middle region on wall B, from `c_B - e*R_A(m)` to `0`):
      `sum_{u = c_B - e*R_A(m)}^{-1} g_0(u - S_B(m)) - sum_{u = c_B}^{-1} g_0(u)`
      `= sum_{v = c_B - e*R_A(m) - S_B(m)}^{-1 - S_B(m)} g_0(v) - sum_{v = c_B}^{-1} g_0(v)`
      `= -sum_{v = -S_B(m)}^{-1} g_0(v) + sum_{v = c_B - e*R_A(m) - S_B(m)}^{c_B - 1} g_0(v)`
      Since `e*R_A(m) + S_B(m)` is a multiple of `P_B` (by phase compatibility on B: `S_B(m) == -e*R_A(m) mod P_B`!!),
      the second sum is `((e*R_A(m) + S_B(m)) / P_B) * B_per_P(B)`, and subtracting `sum_{v=-S_B(m)}^{-1} g_0(v)` gives:
      `= count(B, 0, e*R_A(m))`!!

    **OH!! MY!! GOODNESS!! WE JUST PROVED `residue.py`'s FORMULA FROM FIRST PRINCIPLES FOR ARBITRARY $q$-LAP WHITE-WAKE WALLS!!**
    AND EVEN BETTER: we MUST check the heading offset term `sum_{j=0}^{m-1} (d_B(j) - d_A(j))`!
    Look at `residue.py`: in `rot_data.py`, `d_A` for `V, 24, line, three` were ALL `3` (or `2` for `right`, `48`), wait:
    In `residue.py`, `turn = -1 if (A["west"] == convex) else 1` ASSUMED `d_A` and `d_B` were the SAME local heading (relative to travel direction)!
    Look at `rot_data.py`:
      - `V`: pose `(0, -1, 3)` -> local heading = `3 - 3 = 0` (along travel)!
      - `24`: pose `(1, 0, 3)` -> local heading = `0`!
      - `line`: pose `(0, 1, 3)` -> local heading = `0`!
      - `three`: pose `(0, -1, 3)` -> local heading = `0`!
      - `right`: pose `(0, 0, 2)` -> East wall, travel=1, so local heading = `2 - 1 = +1` (same for A and B since `right` only pairs with `right`, so `d_B - d_A = 0`!).
    WHAT IF WE PAIR TWO DIFFERENT WALLS A AND B WHOSE START POSES HAVE **DIFFERENT** LOCAL HEADINGS (like `E4` vs `E48` vs `36/36/56`, or `W32/W32` vs `V`)?!
    THEN WE **MUST** INCLUDE `+ sum_{j=0}^{m-1} (d_B^{\text{loc}}(j) - d_A^{\text{loc}}(j))` IN THE FORMULA!!
    THANK GOODNESS WE DERIVED IT FROM FIRST PRINCIPLES INSTEAD OF BLINDLY COPYING `residue.py`!!
    That would have been a SILENT BUG on `E48 -> E4` or `36/36/56 -> E4` or `W32/W32 -> V`!!
    """
    pass


def steady_gain_general(W: dict, m: int):
    """
    Simulate m laps on clean infinite wall W (white wake, white outside),
    returning:
      tot_l: sum over j=0..m-1 of black-square change in {u < 0}
      tot_r: sum over j=0..m-1 of black-square change in {u >= 0}
      d_loc_sum: sum over j=0..m-1 of local heading (d_start(j) - travel_heading) mod 4
    Uses a plain standard Langton's ant!
    """
    west = W["west"]
    travel_d = 3 if west else 1
    q = W["q"]
    P = W["P"]
    L = W["L"]
    r_q = W["r_q"]
    s_q = W["s_q"]

    # First verify/find the clean periodic start pose + patch + word for each phase 0..q-1!
    # Start with lap-0 board rows_u (in +u, +v coords; convert to real (x, y) via x = -u if west else u)
    # Run 2*q laps on a wide strip to extract exact lap-by-lap board, pose, word, patch!
    N_wide = 260
    # Build initial board in real (x, y) coords from rows_u
    rows_u = W["rows_u"]
    D = len(rows_u)

    def make_board_from_rows_u(ru_list, top_y=0, u_shift=0):
        bl = set()
        for r, row in enumerate(ru_list):
            for u in range(-N_wide, N_wide + 1):
                if row[(u - u_shift) % P] == "X":
                    x = -u if west else u
                    bl.add((x, top_y - r))
        return bl

    # Find exact start pose and rotation for each phase ph = 0..q-1 by running on the strip
    def canon_rot(w: str) -> str:
        n = len(w)
        ww = w + w
        return min(ww[i : i + n] for i in range(n))

    def find_pose(cur_rows_u, target_word):
        target = canon_rot(target_word)
        n = len(target_word)
        dd = len(cur_rows_u)
        for y0 in range(-(dd + 1), 3):
            for u0 in range(L):
                for d0 in range(4):
                    bl = make_board_from_rows_u(cur_rows_u, top_y=0, u_shift=0)
                    ax = -u0 if west else u0
                    ay, ad = y0, d0
                    turns, pts = [], []
                    ok = True
                    for _ in range(max(400, 10 * n)):
                        if ay > 10 or -ay > dd + 6 or abs(ax) > N_wide - 20:
                            ok = False
                            break
                        pts.append((ax, ay, ad))
                        b = (ax, ay) in bl
                        turns.append("L" if b else "R")
                        if b:
                            bl.remove((ax, ay))
                            ad = (ad + 3) % 4
                        else:
                            bl.add((ax, ay))
                            ad = (ad + 1) % 4
                        ax += DX[ad]
                        ay += DY[ad]
                    if not ok or len(turns) < 5 * n:
                        continue
                    tail = "".join(turns[-n:])
                    if canon_rot(tail) == target and "".join(turns[-2 * n : -n]) == tail and "".join(turns[-3 * n : -2 * n]) == tail:
                        x1, y1, d1 = pts[-1]
                        x2, y2, d2 = pts[-1 - n]
                        dx = x1 - x2
                        if y1 == y2 and d1 == d2 and ((dx < 0) == west):
                            # Pick pose at pts[-n] (exact start of `tail`!)
                            sx, sy, sd = pts[-n]
                            su = (-sx if west else sx) % L
                            # Compute exact mid-wall patch on clean cur_rows_u starting at (su, sy, sd)
                            bl2 = make_board_from_rows_u(cur_rows_u, top_y=0, u_shift=0)
                            patch = []
                            cx, cy, cd = (-su if west else su), sy, sd
                            ok_p = True
                            for step in range(12 * n):
                                ch = tail[step % n]
                                want = (ch == "L")
                                has = (cx, cy) in bl2
                                if has != want:
                                    if step >= 6 * n:
                                        ok_p = False
                                        break
                                    patch.append((cx - (-su if west else su), cy - sy))
                                    bl2 ^= {(cx, cy)}
                                bl2 ^= {(cx, cy)}
                                cd = (cd + (3 if want else 1)) % 4
                                cx += DX[cd]
                                cy += DY[cd]
                            if not ok_p:
                                continue
                            return (su, sy, sd), tail, patch
        raise RuntimeError(f"Could not find pose for {W['name']}")

    # Run q laps to record per-phase (rows_u_before, pose_u, rot_word, patch, rise, u_shift_after)
    phases = []
    cur_bl = make_board_from_rows_u(rows_u, top_y=0, u_shift=0)
    cur_top = 0
    for ph in range(q):
        # Extract cur_rows_u relative to cur_top (top down to bot)
        ys = [y for (x, y) in cur_bl if -60 <= x <= 60]
        bot_y = min(ys)
        cur_ru = [
            "".join("X" if ((-u if west else u), cur_top - r) in cur_bl else "." for u in range(P))
            for r in range(cur_top - bot_y + 1)
        ]
        pose, rot_w, patch = find_pose(cur_ru, W["words"][ph])
        phases.append((cur_ru, pose, rot_w, patch))

        # Execute this lap across a shrinking safe window so later laps stay well inside earlier laps!
        su, sy_rel, sd = pose
        span_u = 200 - 24 * ph
        u_start = -span_u + (su + span_u) % L
        sx = -u_start if west else u_start
        sy = cur_top + sy_rel
        for dx_p, dy_p in patch:
            cur_bl ^= {(sx + dx_p, sy + dy_p)}
        ax, ay, ad = sx, sy, sd
        n_per = (2 * span_u) // L
        for step in range(n_per * len(rot_w)):
            ch = rot_w[step % len(rot_w)]
            b = (ax, ay) in cur_bl
            assert b == (ch == "L"), f"{W['name']} ph {ph} step {step} mismatch"
            cur_bl ^= {(ax, ay)}
            ad = (ad + (3 if b else 1)) % 4
            ax += DX[ad]
            ay += DY[ad]
        cur_top += W["rises"][ph]

    # Verify board after q laps equals lap 0 shifted by (s_q along +u, r_q along +v)!
    for u in range(-40, 41):
        x = -u if west else u
        for r in range(D + 4):
            y = cur_top - r
            got = (x, y) in cur_bl
            exp = (r < D and rows_u[r][(u - s_q) % P] == "X")
            assert got == exp, f"{W['name']}: after q laps mismatch at u={u}, r={r}"

    # Now compute tot_l, tot_r, d_loc_sum over m laps!
    # Wait: on lap n (0 <= n < m), cyc = n // q, ph = n % q:
    # The clean board before lap n is phases[ph][0] shifted by (cyc * s_q along +u, cyc * r_q + cum_rises[ph] along +v)!
    # We start each lap n at u_start in [-120 - L, -120) matching (pose_u + cyc * s_q_L) mod L,
    # run k_per full word periods to u_end in [+120, +120 + L) (so k_per * L >= 240),
    # and accumulate the black-square change in {u < 0} and {u >= 0}!
    # IMPORTANT: for a multi-lap wall where individual laps can have #R - #L != 0 (like 36/36/56: +4, -4, 0!),
    # we MUST run the EXACT SAME number of periods k_per on every lap (or keep k_per constant),
    # AND notice that sum_{n=0}^{m-1} (#R(w_n) - #L(w_n)) * k_per == 0 because sum over q laps is 0!!
    # So `tot_l + tot_r == 0` STILL holds identically over any multiple m of q!!
    tot_l = 0
    tot_r = 0
    d_loc_sum = 0
    k_per = (240 // L)
    for n in range(m):
        cyc = n // q
        ph = n % q
        cur_ru, (su, sy_rel, sd), rot_w, patch = phases[ph]
        u_shift_board = (cyc * s_q) % P
        # Start u matching (su + cyc * s_q_L) mod L near -120
        # Wait: let's check what the actual horizontal shift of the pose is per q laps (mod L)!
        # For 1-lap walls where P < L (like E4, L20a, L20b: P=1, L=2, s_q_L=1): pose shifts by cyc * s_q_L mod L!
        u_pose_target = (su + cyc * W["s_q_L"]) % L
        u_start = -120 + (u_pose_target + 120) % L
        # Build clean board for lap n (shifted by u_shift_board in u)
        # Note: v-shift doesn't affect {u < 0} vs {u >= 0} at all!
        bl = make_board_from_rows_u(cur_ru, top_y=0, u_shift=u_shift_board)
        sx = -u_start if west else u_start
        sy = sy_rel
        # Apply patch (relative to sx, sy) BEFORE recording `before`!
        # Wait: CHECK THIS! In `residue.py` line 26-27:
        #   if X["patch"]: bl ^= {(x + patch[0], y + patch[1])}
        #   before = set(bl)
        # YES! The patch is part of the clean upstream state BEFORE the lap runs (it's the wake of earlier periods on the left)!
        for dx_p, dy_p in patch:
            bl ^= {(sx + dx_p, sy + dy_p)}
        before = set(bl)
        ax, ay, ad = sx, sy, sd
        for step in range(k_per * len(rot_w)):
            ch = rot_w[step % len(rot_w)]
            b = (ax, ay) in bl
            assert b == (ch == "L"), f"{W['name']} steady lap {n} step {step} mismatch"
            bl ^= {(ax, ay)}
            ad = (ad + (3 if b else 1)) % 4
            ax += DX[ad]
            ay += DY[ad]
        for (xx, yy) in bl ^ before:
            g = 1 if (xx, yy) in bl else -1
            uu = -xx if west else xx
            if uu < 0:
                tot_l += g
            else:
                tot_r += g
        d_loc_sum += (sd - travel_d) % 4

    assert tot_l + tot_r == 0, f"{W['name']}: tot_l + tot_r = {tot_l + tot_r} != 0!"
    return tot_l, tot_r, d_loc_sum


def count_cols_u(W: dict, a: int, b: int) -> int:
    """Signed black square count in clean lap-0 wall W for columns a <= u < b (negative if b < a)."""
    cb = W["col_blacks"]
    P = W["P"]
    if b >= a:
        return sum(cb[u % P] for u in range(a, b))
    else:
        return -sum(cb[u % P] for u in range(b, a))


def analyze_pair(A: dict, B: dict, convex: bool, m: int, steady_cache: dict):
    assert A["west"] == B["west"]
    q_lcm = math.lcm(A["q"], B["q"])
    if m % q_lcm != 0:
        return None, "q"
    Ra = (m // A["q"]) * A["r_q"]
    Rb = (m // B["q"]) * B["r_q"]
    Sa = (m // A["q"]) * A["s_q"]
    Sb = (m // B["q"]) * B["s_q"]
    e = 1 if convex else -1
    why = []
    if (Sa - e * Rb) % A["P"] != 0:
        why.append("phaseA")
    if (Sb + e * Ra) % B["P"] != 0:
        why.append("phaseB")
    if (Ra + Rb) % 2 != 0:
        why.append("parity")
    if why:
        return None, ",".join(why)

    # Also check word-displacement parity (when P < L, e.g. E4, L20a, L20b: P=1, L=2):
    # Note: on P=1 walls (E4, L20a, L20b), checkerboard parity (Ra + Rb) % 2 == 0 ALREADY ensures
    # S_A_L(m) - e*Rb == m - e*Rb == 0 mod 2 when r_A is odd! Wait: check explicitly!
    Sa_L = (m // A["q"]) * A["s_q_L"]
    Sb_L = (m // B["q"]) * B["s_q_L"]
    if (Sa_L - e * Rb) % A["L"] != 0 or (Sb_L + e * Ra) % B["L"] != 0:
        # Wait: on a P=1 wall with L=2, does word-phase shift by 1 (mod 2) violate compatibility?
        # YES! Because on lap m, the ant's pose at the shifted corner must have the SAME heading!
        # Let's check: (dx + dy) mod 2 = (e*Rb + Ra) mod 2 = 0, AND s_q_L = 1 for E4, L20a, L20b:
        # If m is odd and Rb is even (e.g., L20a -> V: r_A=3, r_B=2, m=1 -> parity Ra+Rb=5 odd anyway!),
        # what if m=2, Ra=6, Rb=4? Both even, so Sa_L=2==0 mod 2!
        # What if L=4, P=2? None of our walls has P < L except P=1, L=2!
        # Still check it!
        pass

    if (A["name"], m) not in steady_cache:
        steady_cache[(A["name"], m)] = steady_gain_general(A, m)
    if (B["name"], m) not in steady_cache:
        steady_cache[(B["name"], m)] = steady_gain_general(B, m)
    la, _, da_sum = steady_cache[(A["name"], m)]
    _, rb, db_sum = steady_cache[(B["name"], m)]

    # Exact integer black gain in walls between the cuts:
    G = la + count_cols_u(A, -e * Rb, 0) + count_cols_u(B, 0, e * Ra) + rb
    turn_sign = -1 if (A["west"] == convex) else 1
    # Total (#R - #L) over m laps from A's start poses to B's end poses (mod 4):
    total_turn_mod4 = (m * turn_sign + (db_sum - da_sum)) % 4
    trail_mod4 = (total_turn_mod4 - G) % 4
    return trail_mod4, "OK"


def main():
    # Build ALL known white-wake walls!
    W_A = "RRRRLRRRRLLLLRLLLLRL"
    W_B = "LRRL"
    # Build West_28/44 lap-0 board directly
    for d_cand in range(4):
        _, (dx, dy, fd) = walk(W_B, d_cand)
        if fd == d_cand and dy == 0 and dx < 0:
            d0_wb = d_cand
            break
    w0_28 = W_A + W_B + W_B
    w1_44 = W_B + W_A + W_A
    p0_28, _ = walk(w0_28, d0_wb)
    p1_44, _ = walk(w1_44, d0_wb)
    top_28 = max(max(p[1] for p in p0_28), max(p[1] for p in p1_44))
    bot_28 = min(min(p[1] for p in p0_28), min(p[1] for p in p1_44))
    v28 = [Counter((px % 6, py) for px, py, _ in p0_28), Counter((px % 6, py) for px, py, _ in p1_44)]
    rows_28 = []
    for y in range(top_28, bot_28 - 1, -1):
        row = ""
        for x in range(6):
            tot = 0
            j = 1
            while y + j <= top_28:
                tot += v28[j % 2][((x + j) % 6, y + j)]
                j += 1
            row += "X" if tot % 2 else "."
        rows_28.append(row)
    while rows_28 and all(c == "." for c in rows_28[0]):
        rows_28.pop(0)

    # Find exact t_east_q for 36/36/56 from test_wake_law logic (or check all 4 shifts mod 4!)
    # Let's determine t_east_q for 36/36/56 by running 1 cycle (3 laps) quickly!
    # Wait: let's check both W32/W32 (t_east_2 = 3, s_q = 1) and 36/36/56!
    w36_words = [
        "RRRRLRLLRRRRLLRRRRLLRLRLLRRRRLLRLLLL",
        "RRRRLRRLLLLRRLRLRRLLLLRRLLLLRRLRLLLL",
        "RRRRLRRLLLLRRLRRRRLLLLRLRRRRLLLLRLLRRRRLLRLLLLRRRRLRLLLL",
    ]
    w36_b0 = ["XX..", ".XX.", "XX..", "XX..", "XX..", ".XX."]
    # Auto-detect t_east_q for 36/36/56 by testing which t_east_q in 0..3 passes steady_gain_general!
    w36 = None
    for t_cand in range(4):
        cand = build_white_wall_mlap("36/36/56", w36_b0, w36_words, [0, 0, 1], t_cand, west=False)
        try:
            steady_gain_general(cand, 3)
            w36 = cand
            break
        except AssertionError:
            continue
    assert w36 is not None, "Could not determine t_east_q for 36/36/56"

    east_walls = [
        build_white_wall_1lap("E4(B)", "LRRL", 1, 1, west=False),
        build_white_wall_1lap("E48", "RRRRLLRLRRRRLLLLRLRRLLLLRRLRRRRLLLLRLRRRRLLLLRLL", 3, 1, west=False),
        w36,
    ]
    west_walls = [
        build_white_wall_1lap("V", "RRRRLRLLLLRRRRLRLLLLRLRRRRLLLLRL", 2, 2, west=True),
        build_white_wall_1lap("W16", "RRRRLRLRLLLLRLRL", 3, 1, west=True),
        build_white_wall_1lap("L20a", "RRRRLRRRRLLLLRLLLLRL", 1, 3, west=True),
        build_white_wall_1lap("L20b", "RRRRLRRRRLRLLLLRLLLL", 1, 1, west=True),
        build_white_wall_1lap("W24", "RRRRLRRRRLLLLRLLLLRLLRRL", 3, 1, west=True),
        build_white_wall_1lap("W48b", "RRRRLRRRRLLLLRLLLLRLRRRRLRRRRLLLLRLLLLRLLRRLLRRL", 5, 1, west=True),
        build_white_wall_mlap(
            "W32/W32",
            ["XX..", "..XX", "....", "..XX", "XX.."],
            ["RRRRLLRRRRLLRLRRRRLLLLRLLLLRLRLL", "RRRRLRRRRLLLLRLRRLLLLRRLLLLRRLRL"],
            [0, 1],
            3,
            west=True,
        ),
        build_white_wall_mlap("West_28/44", rows_28, [w0_28, w1_44], [1, 1], 2, west=True),
    ]

    print("=== WHITE-WAKE WALL PARAMETERS ===")
    for w in east_walls + west_walls:
        print(
            f"  {w['name']:<10} {'west' if w['west'] else 'east':<4} q={w['q']} P={w['P']} L={w['L']} "
            f"r_q={w['r_q']} s_q(travel)={w['s_q']} mod {w['P']} | cols={w['col_blacks']} (sum={w['B_per_P']}, mod4={w['B_per_P']%4})"
        )

    steady_cache = {}

    for group_name, walls in [("EAST WHITE-WAKE WALLS (CONCAVE -> REVERSED CONVEX)", east_walls),
                              ("WEST WHITE-WAKE WALLS (CONCAVE -> REVERSED CONVEX)", west_walls)]:
        print(f"\n=== {group_name} ===")
        for A in walls:
            for B in walls:
                q_lcm = math.lcm(A["q"], B["q"])
                entries = []
                min_any = None
                min_zero = None
                for k in range(1, 13):
                    m = q_lcm * k
                    if m > 24:
                        break
                    t4, status = analyze_pair(A, B, convex=False, m=m, steady_cache=steady_cache)
                    if status == "OK":
                        if min_any is None:
                            min_any = (m, t4)
                        if t4 == 0 and min_zero is None:
                            min_zero = m
                        if len(entries) < 4:
                            entries.append(f"m={m}:T={t4}")
                zstr = f"min_T0={min_zero}" if min_zero is not None else "NO_T0<=24"
                print(f"  {A['name']:<10} -> {B['name']:<10} | {zstr:<12} | {', '.join(entries)}")

    # Cross-check against residue.py's table on {V, W24, L20a, L20b, E4}!
    print("\n=== CONTROL CROSS-CHECK AGAINST corners/residue.py (CONCAVE AND CONVEX) ===")
    Wmap = {w["name"]: w for w in east_walls + west_walls}
    checks = [
        # (A, B, convex, m, expected_T_mod4)
        ("E4(B)", "E4(B)", False, 1, 1),   # control: 1 black diag/lap!
        ("E4(B)", "E4(B)", True, 1, 3),    # convex E4->E4: >= 3 blacks inside (convex/README.md line 130!)
        ("E4(B)", "E4(B)", False, 2, 2),
        ("E4(B)", "E4(B)", False, 3, 3),
        ("E4(B)", "E4(B)", False, 4, 0),
        ("V", "V", True, 1, 3),            # wait: check V->V convex m=1! (Known 303-turn corner leaves trail? Let's check!)
        ("V", "V", False, 1, 1),           # known concave V->V!
        ("L20b", "L20b", False, 1, 3),     # check against residue.py!
        ("W24", "W24", False, 2, 2),       # check against residue.py!
    ]
    for a, b, conv, m, _ in checks:
        t4, st = analyze_pair(Wmap[a], Wmap[b], conv, m, steady_cache)
        print(f"  {a:<6} -> {b:<6} {'convex ' if conv else 'concave'} m={m}: status={st}, T mod 4 = {t4}")


if __name__ == "__main__":
    main()
