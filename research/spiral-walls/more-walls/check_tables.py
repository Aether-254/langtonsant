#!/usr/bin/env python3
"""
Independent finite-table checker for the infinite-alphabet wall proof
over A = {B} U {X_k : k >= 0}.

Follows the exact conventions of TwelveSquareSpiral.lean and DataWalls.lean:
  - x grows East (+1), y grows North (+1)
  - R (white / False): turn right (dx, dy) -> (dy, -dx), flip square, step
  - L (black / True):  turn left  (dx, dy) -> (-dy, dx), flip square, step
"""

from itertools import product


def word_B() -> str:
    return "LRRL"


def word_Xk(k: int) -> str:
    assert k >= 0
    return (
        "RRRRL"
        + "RRLL" * k
        + "RRRR"
        + "LLRR" * k
        + "LLLL"
        + "RRLL" * k
        + "RLLRRRRLLRLRRRRLLLLRLLRLRRL"
    )


def trace_word(w: str, x: int = 0, y: int = 0, dx: int = 1, dy: int = 0):
    """Return (events, (x_end, y_end, dx_end, dy_end)) where events is list of (x, y, turn_char)."""
    events = []
    for ch in w:
        events.append((x, y, ch))
        if ch == "L":
            dx, dy = -dy, dx
        elif ch == "R":
            dx, dy = dy, -dx
        else:
            raise ValueError(f"bad turn {ch}")
        x += dx
        y += dy
    return events, (x, y, dx, dy)


def visit_map(events):
    """Group turn characters by (x, y) in chronological order."""
    v = {}
    for x, y, ch in events:
        v.setdefault((x, y), []).append(ch)
    return {pos: "".join(turns) for pos, turns in v.items()}


def good(start_black: bool, turns: str) -> bool:
    """Does `turns` alternate R/L starting from `start_black` (False -> 'R', True -> 'L')?"""
    cur = start_black
    for ch in turns:
        expected = "L" if cur else "R"
        if ch != expected:
            return False
        cur = not cur
    return True


def par(start_black: bool, turns: str) -> bool:
    """Final colour after applying `turns` (each visit flips the square)."""
    return start_black ^ (len(turns) % 2 == 1)


def formula_v0_B():
    """Closed-form non-empty visit lists v0(B, u, y) from the paper proof."""
    return {
        (0, 0): "L",
        (0, 1): "R",
        (1, 1): "R",
        (1, 0): "L",
    }


def formula_v0_Xk(k: int):
    """Closed-form non-empty visit lists v0(X_k, u, y) from the inductive paper proof."""
    assert k >= 0
    d = {
        (-1, -1): "R",
        (-1, 0): "RL",
        (-1, 1): "L",
        (0, -1): "R",
    }
    if k == 0:
        d[(0, 0)] = "RLRL"
        d[(0, 1)] = "RLRL"
        d[(0, 2)] = "RL"
        d[(0, 3)] = "R"
    else:
        d[(0, 0)] = "RLRL"
        d[(0, 1)] = "RLR"
        for u in range(1, 2 * k):
            d[(u, 0)] = "LRL"
            d[(u, 1)] = "RLR"
        d[(2 * k, 0)] = "LRL"
        d[(2 * k, 1)] = "RLRL"
        d[(2 * k, 2)] = "RL"
        d[(2 * k, 3)] = "R"

    # Tail columns u = 2k + 1 .. 2k + 5
    d[(2 * k + 1, -1)] = "R"
    d[(2 * k + 1, 0)] = "RLRL"
    d[(2 * k + 1, 1)] = "RLRL"
    d[(2 * k + 1, 2)] = "LR"
    d[(2 * k + 1, 3)] = "R"

    d[(2 * k + 2, -1)] = "RL"
    d[(2 * k + 2, 0)] = "RLR"
    d[(2 * k + 2, 1)] = "L"

    d[(2 * k + 3, -1)] = "L"
    d[(2 * k + 3, 0)] = "R"

    d[(2 * k + 4, 0)] = "L"
    d[(2 * k + 4, 1)] = "R"

    d[(2 * k + 5, 0)] = "L"
    d[(2 * k + 5, 1)] = "R"
    return d


# The 9 distinct column visit vectors C = (y=3, y=2, y=1, y=0, y=-1) on a single lap
COL_TYPES = {
    "B0":  ("",  "",   "R",    "L",    ""),   # B col 0, B col 1 before B, X_k col 2k+4, X_k col 2k+5 before B
    "B1X": ("",  "",   "RL",   "LRL",  "R"),  # B col 1 before X, or X_k col 2k+5 before X
    "X00": ("R", "RL", "RLRL", "RLRL", "R"),  # X_0 col 0
    "H":   ("",  "",   "RLR",  "RLRL", "R"),  # X_k (k>=1) col 0
    "M":   ("",  "",   "RLR",  "LRL",  ""),   # X_k (k>=1) cols 1 .. 2k-1
    "J":   ("R", "RL", "RLRL", "LRL",  ""),   # X_k (k>=1) col 2k
    "T1":  ("R", "LR", "RLRL", "RLRL", "R"),  # X_k (k>=0) col 2k+1
    "T2":  ("",  "",   "L",    "RLR",  "RL"), # X_k (k>=0) col 2k+2
    "T3":  ("",  "",   "",     "R",    "L"),  # X_k (k>=0) col 2k+3
}


def check_step_by_step_induction():
    """Check the 7-segment inductive decomposition and closed-form visit tables for B and X_0..X_20."""
    ev_b, fin_b = trace_word(word_B(), 0, 0, 1, 0)
    assert fin_b == (2, 0, 1, 0), f"B endpoint mismatch: {fin_b}"
    assert visit_map(ev_b) == formula_v0_B(), "B visit map mismatch"

    for k in range(21):
        w = word_Xk(k)
        assert len(w) == 40 + 12 * k
        ev, fin = trace_word(w, 0, 0, 1, 0)
        assert fin == (6 + 2 * k, 0, 1, 0), f"X_{k} endpoint mismatch: {fin}"

        # Check intermediate segment endpoints directly
        idx = 0
        seg_specs = [
            ("P0", "RRRRL", (0, 1, 0, 1)),
            ("R1", "RRLL" * k, (2 * k, 1, 0, 1)),
            ("T1", "RRRR", (2 * k, 1, 0, 1)),
            ("L1", "LLRR" * k, (0, 1, 0, 1)),
            ("T2", "LLLL", (0, 1, 0, 1)),
            ("R2", "RRLL" * k, (2 * k, 1, 0, 1)),
            ("S",  "RLLRRRRLLRLRRRRLLLLRLLRLRRL", (6 + 2 * k, 0, 1, 0)),
        ]
        cx, cy, cdx, cdy = 0, 0, 1, 0
        for name, sw, expected_end in seg_specs:
            assert w[idx : idx + len(sw)] == sw
            _, end_state = trace_word(sw, cx, cy, cdx, cdy)
            assert end_state == expected_end, f"X_{k} seg {name}: {end_state} != {expected_end}"
            cx, cy, cdx, cdy = end_state
            idx += len(sw)
        assert idx == len(w)

        vm = visit_map(ev)
        fm = formula_v0_Xk(k)
        assert vm == fm, f"X_{k} closed-form visit map mismatch!"

        # Check bounding box: -1 <= u <= 5 + 2k, -1 <= y <= 3
        for (ux, uy) in vm:
            assert -1 <= ux <= 5 + 2 * k, f"X_{k} x out of bounds: {ux}"
            assert -1 <= uy <= 3, f"X_{k} y out of bounds: {uy}"

        # Check intra-piece alternation at every visited square
        for (ux, uy), turns in vm.items():
            first_black = turns[0] == "L"
            assert good(first_black, turns), f"X_{k} non-alternating at {(ux, uy)}: {turns}"

    print("[PASS] Step-by-step segment endpoints, bounding boxes, and closed-form v0 tables verified for B and X_0..X_20.")


def piece_col_sequence(piece, next_is_X: bool):
    """Expected column-type sequence emitted by `piece` ('B' or ('X', k)) given whether next piece is X."""
    last = "B1X" if next_is_X else "B0"
    if piece == "B":
        return ["B0", last]
    kind, k = piece
    assert kind == "X" and k >= 0
    if k == 0:
        return ["X00", "T1", "T2", "T3", "B0", last]
    return ["H"] + ["M"] * (2 * k - 1) + ["J", "T1", "T2", "T3", "B0", last]


def check_seam_and_column_types():
    """Verify on multi-piece strips that true simulated single-lap visits match COL_TYPES."""
    alphabet = ["B", ("X", 0), ("X", 1), ("X", 2), ("X", 3)]
    tested = 0
    for seq in product(alphabet, repeat=4):
        # Run all 4 pieces consecutively on lap 0 starting at x=0, y=0, East
        x, y, dx, dy = 0, 0, 1, 0
        starts = []
        all_events = []
        for p in seq:
            starts.append(x)
            w = word_B() if p == "B" else word_Xk(p[1])
            ev, (x, y, dx, dy) = trace_word(w, x, y, dx, dy)
            all_events.extend(ev)
        ends = starts[1:] + [x]
        vm = visit_map(all_events)

        # Check the interior pieces p_1 and p_2 (which have both left and right neighbours!)
        for idx in (1, 2):
            p = seq[idx]
            nxt = seq[idx + 1]
            next_is_X = nxt != "B"
            expected_cols = piece_col_sequence(p, next_is_X)
            assert len(expected_cols) == ends[idx] - starts[idx]
            for offset, ctype in enumerate(expected_cols):
                col_x = starts[idx] + offset
                actual_vec = tuple(vm.get((col_x, ry), "") for ry in (3, 2, 1, 0, -1))
                assert actual_vec == COL_TYPES[ctype], (
                    f"Mismatch in {seq} piece {idx} col {offset}: {actual_vec} != {COL_TYPES[ctype]}"
                )
        tested += 1
    print(f"[PASS] Seam matching & 9 column types verified across all {tested} 4-piece combinations of B, X_0..X_3.")


def reachable_5_windows():
    """
    Build the exact column-type automaton (SFT) for ALL infinite sequences over {B} U {X_k : k >= 0}
    and enumerate EVERY reachable 5-column window (C_{Z-3}, C_{Z-2}, C_{Z-1}, C_Z, C_{Z+1}).

    Note on transitions in infinite concatenations of:
      B   -> B0_a, (B0_end | B1X_end)
      X_0 -> X00, T1, T2, T3, B0_a, (B0_end | B1X_end)
      X_k -> H, M^(2k-1), J, T1, T2, T3, B0_a, (B0_end | B1X_end)   (k >= 1)
    Notice M only appears in odd-length runs M^(2k-1) (1, 3, 5, ...).
    Any window of length 5 can see at most 5 consecutive symbols, so {B, X_0, X_1, X_2, X_3}
    already generates EVERY 5-column window that can EVER occur for ANY sequence with arbitrary k >= 0!
    We verify this both via the finite-state grammar AND by enumerating strips over {B, X_0, X_1, X_2, X_3, X_4}.
    """
    # Method A: direct generation from all 6-piece tuples over {B, X_0, X_1, X_2, X_3}
    # (Each piece has width >= 2, so 4 interior pieces have width >= 8 > 5, covering all 5-windows;
    #Wait: could B, B, B, B have width 8? To cover 5-windows spanning 4 pieces of width 2 (e.g. end of p0, p1, p2, start of p3),
    # 5 interior pieces in a 7-piece tuple over {B, X_0..X_3} is huge? 5^5 = 3125, tiny!)
    alphabet_3 = ["B", ("X", 0), ("X", 1), ("X", 2), ("X", 3)]
    windows_3 = set()
    for seq in product(alphabet_3, repeat=5):
        cols = []
        for i in range(4):
            cols.extend(piece_col_sequence(seq[i], seq[i + 1] != "B"))
        # Drop col 0 of seq[0] ONLY if seq[0] might depend on seq[-1]? Wait: piece_col_sequence(seq[0], ...)
        # does NOT depend on seq[-1] at all! Every piece's column vector sequence depends ONLY on itself and next_is_X!
        for j in range(len(cols) - 4):
            windows_3.add(tuple(cols[j : j + 5]))

    # Check adding X_4 (width 14, M^7) adds ZERO new 5-windows!
    alphabet_4 = ["B", ("X", 0), ("X", 1), ("X", 2), ("X", 3), ("X", 4)]
    windows_4 = set()
    for seq in product(alphabet_4, repeat=4):
        cols = []
        for i in range(3):
            cols.extend(piece_col_sequence(seq[i], seq[i + 1] != "B"))
        # Also include B^4 from windows_3; wait: 3 pieces of B has 6 cols (two 5-windows), whereas B,B,B,X has 5-windows
        for j in range(len(cols) - 4):
            windows_4.add(tuple(cols[j : j + 5]))
    assert windows_4.issubset(windows_3), f"New windows at k=4?! {windows_4 - windows_3}"

    return sorted(windows_3)


def history_of_window(win5) -> str:
    """
    H(Z) = C(Z-3)_{y=3} ++ C(Z-2)_{y=2} ++ C(Z-1)_{y=1} ++ C(Z)_{y=0} ++ C(Z+1)_{y=-1}.
    In COL_TYPES, index 0 is y=3, 1 is y=2, 2 is y=1, 3 is y=0, 4 is y=-1.
    """
    return "".join(COL_TYPES[win5[r]][r] for r in range(5))


def check_all_5_windows_and_controls():
    windows = reachable_5_windows()
    print(f"[INFO] Total distinct reachable 5-column windows across the entire infinite alphabet: {len(windows)}")
    assert len(windows) > 0

    for w5 in windows:
        h = history_of_window(w5)
        assert good(False, h), f"5-window FAILED alternation from white: {w5} -> {h}"

    print(f"[PASS] All {len(windows)} reachable 5-column windows alternate R, L, R, L... starting from white (R)!")

    # --- NEGATIVE CONTROLS ---
    # Control 1: wrong horizontal shift per lap t = 0 (vertical history at fixed x instead of diagonal Z = a + b)
    bad_t0_ok = True
    for ctype, vec in COL_TYPES.items():
        h_t0 = "".join(vec)  # y=3, 2, 1, 0, -1 at the SAME column x
        if not good(False, h_t0):
            bad_t0_ok = False
            break
    assert not bad_t0_ok, "Control 1 failed: wrong shift t = 0 should be rejected!"

    # Control 2: wrong horizontal shift per lap t = +1 (diagonal a - b instead of a + b)
    bad_t_plus1_ok = True
    for w5 in windows:
        h_plus1 = "".join(COL_TYPES[w5[4 - r]][r] for r in range(5))
        if not good(False, h_plus1):
            bad_t_plus1_ok = False
            break
    assert not bad_t_plus1_ok, "Control 2 failed: wrong shift t = +1 should be rejected!"

    # Control 3: perturbing one pair of turns in X_1 (swap step 10 and 11) breaks single-lap / multi-lap consistency
    w_x1 = list(word_Xk(1))
    for i in range(len(w_x1) - 1):
        if w_x1[i] != w_x1[i + 1]:
            w_x1[i], w_x1[i + 1] = w_x1[i + 1], w_x1[i]
            break
    ev_bad, fin_bad = trace_word("".join(w_x1), 0, 0, 1, 0)
    vm_bad = visit_map(ev_bad)
    # Either endpoint changes or intra/inter-lap alternation fails
    perturbation_caught = fin_bad != (8, 0, 1, 0)
    if not perturbation_caught:
        for turns in vm_bad.values():
            if not good(turns[0] == "L", turns):
                perturbation_caught = True
                break
    assert perturbation_caught, "Control 3 failed: perturbed X_1 word should be rejected!"
    print("[PASS] All 3 negative controls (t=0, t=+1, swapped turns in X_1) properly rejected.")


def check_decoding_and_injectivity():
    """
    Verify forward and backward decoding of piece P_i on `wall c 1` (after lap 0, m = 0):
      - Forward from x_i = pos(i):
          1. wall(c, 1, x_i, -1) is False iff P_i == B, True iff P_i == X_k.
          2. If P_i == X_k, k is the least j >= 0 with wall(c, 1, x_i + 2*j, 3) == True.
      - Backward from x_{i+1} = pos(i+1):
          1. wall(c, 1, x_{i+1} - 6, 3) is False iff P_i == B, True iff P_i == X_k.
          2. If P_i == X_k, k is the least j >= 0 with wall(c, 1, x_{i+1} - 6 - 2*j, -1) == True.

    Note how `wall(c, 1, a, b)` (before lap 1, i.e. all laps m <= 0 applied) is computed from COL_TYPES:
      Laps visiting (a, b) with m <= 0 are m in {b-3, b-2, b-1, b, b+1} intersect (-inf, 0]:
        - For b = 3:  only m = 0 (r = 3 -> C(a)_{y=3})
        - For b = -1: all 5 laps m = -4, -3, -2, -1, 0 have m <= 0! So it is the full 5-lap parity at Z = a - 1!
    """
    alphabet = ["B", ("X", 0), ("X", 1), ("X", 2), ("X", 3), ("X", 4)]
    count = 0
    # Need enough left context (at least 4 columns left of piece_mid's start x_i, so 3 pieces on the left)
    # and 1 piece on the right (for next_is_X). Let's test all 5-piece sequences [p0, p1, p2, p3, p4] and decode p3!
    for seq in product(alphabet, repeat=5):
        cols = []
        starts = []
        for idx in range(4):
            starts.append(len(cols))
            cols.extend(piece_col_sequence(seq[idx], seq[idx + 1] != "B"))
        end_p3 = len(cols)
        start_p3 = starts[3]  # >= 2 + 2 + 2 = 6, so start_p3 - 4 >= 2 >= 0!

        def wall_after_lap0(a: int, b: int) -> bool:
            # Apply laps m = b - 3 .. min(0, b + 1), i.e., r = b - m from 3 down to max(-1, b)
            # In COL_TYPES[ctype][idx], idx = 3 - r (since idx 0->y=3, 1->y=2, 2->y=1, 3->y=0, 4->y=-1)
            turns = []
            for m in range(b - 3, min(0, b + 1) + 1):
                ry = b - m  # in {3, 2, 1, 0, -1}
                col_x = a + m
                assert 0 <= col_x < len(cols)
                idx_r = 3 - ry
                turns.append(COL_TYPES[cols[col_x]][idx_r])
            full = "".join(turns)
            assert good(False, full)
            return par(False, full)

        target = seq[3]

        # 1. Forward decode from x_i = start_p3
        is_x_fwd = wall_after_lap0(start_p3, -1)
        if not is_x_fwd:
            decoded_fwd = "B"
        else:
            j = 0
            while not wall_after_lap0(start_p3 + 2 * j, 3):
                j += 1
                assert start_p3 + 2 * j < end_p3
            decoded_fwd = ("X", j)
        assert decoded_fwd == target, f"Forward decode failed for {seq}: got {decoded_fwd}, expected {target}"

        # 2. Backward decode from x_{i+1} = end_p3
        is_x_bwd = wall_after_lap0(end_p3 - 6, 3)
        if not is_x_bwd:
            decoded_bwd = "B"
        else:
            j = 0
            while not wall_after_lap0(end_p3 - 6 - 2 * j, -1):
                j += 1
                assert end_p3 - 6 - 2 * j >= 0
            decoded_bwd = ("X", j)
        assert decoded_bwd == target, f"Backward decode failed for {seq}: got {decoded_bwd}, expected {target}"
        count += 1

    print(f"[PASS] Forward and backward injectivity/decoding verified across all {count} 5-piece contexts over B, X_0..X_4.")


def tile_black_offsets(piece):
    """
    Context-free active-band initial black squares (u, y) in [0..w-1] x [-1..3]
    before a lap, from the Local Tile Decomposition Theorem:
      - B (w = 2):
          y = 0: u in {0, 1}
      - X_k (k >= 0, w = 6 + 2k):
          y = +3: none
          y = +2: u in {2k+1, 2k+2}
          y = +1: u in {2k+2, 2k+3}
          y =  0: u in {1..2k} U {2k+4, 2k+5}
          y = -1: u in {2k+3, 2k+4}
    """
    if piece == "B":
        return {(0, 0), (1, 0)}
    kind, k = piece
    assert kind == "X" and k >= 0
    blacks = {
        (2 * k + 1, 2), (2 * k + 2, 2),
        (2 * k + 2, 1), (2 * k + 3, 1),
        (2 * k + 4, 0), (2 * k + 5, 0),
        (2 * k + 3, -1), (2 * k + 4, -1),
    }
    for u in range(1, 2 * k + 1):
        blacks.add((u, 0))
    return blacks


def check_context_free_tile_invariant():
    """
    Directly simulate a plain ant on a single piece P in {B, X_0..X_20} starting from:
      - Universal seam at u = -1: ONLY (-1, 1) is black in y in [-1..4]
      - Context-free Tile(P) on u in [0..w-1], y in [-1..4] (row y=4 is white outside)
    Verify:
      1. The plain ant starting at (0, 0) facing East (1, 0) makes EXACTLY the turn word of P
         and ends at (w, 0) facing East (1, 0), touching only u in [-1..w-1], y in [-1..3].
      2. Column u = w - 1 is left in the exact Universal Seam state {(w - 1, 1)} on y in [-1..3].
      3. Columns u_old in [-1..w-2] on rows y_old in [0..4] (i.e. u_new = u_old + 1 in [0..w-1],
         y_new = y_old - 1 in [-1..3]) match Tile(P) PIXEL FOR PIXEL!
    """
    pieces = ["B"] + [("X", k) for k in range(21)]
    for p in pieces:
        w_str = word_B() if p == "B" else word_Xk(p[1])
        width = 2 if p == "B" else 6 + 2 * p[1]

        black = {(-1, 1)} | set(tile_black_offsets(p))
        x, y, dx, dy = 0, 0, 1, 0
        turns = []
        for _ in range(len(w_str)):
            assert -1 <= x <= width - 1 and -1 <= y <= 3
            if (x, y) in black:
                turns.append("L")
                black.remove((x, y))
                dx, dy = -dy, dx
            else:
                turns.append("R")
                black.add((x, y))
                dx, dy = dy, -dx
            x += dx
            y += dy

        assert "".join(turns) == w_str, f"Turn mismatch on {p}"
        assert (x, y, dx, dy) == (width, 0, 1, 0), f"End state mismatch on {p}"

        # Check universal seam left at u = width - 1 for y in [-1..3]
        seam_after = {ry for ry in range(-1, 4) if (width - 1, ry) in black}
        assert seam_after == {1}, f"Universal seam broken after {p}: {seam_after}"

        # Check shifted slab u_old in [-1..width-2], y_old in [0..4] equals Tile(P) shifted by (-1, +1)
        shifted_tile = set()
        for u_new in range(width):
            for y_new in range(-1, 4):
                u_old = u_new - 1
                y_old = y_new + 1
                if (u_old, y_old) in black:
                    shifted_tile.add((u_new, y_new))
        assert shifted_tile == tile_black_offsets(p), f"Shifted tile mismatch on {p}: {shifted_tile}"

    print("[PASS] Context-free Tile(P) + Universal Seam (-1, +1)-shift invariant verified for B and X_0..X_20.")


def check_lean_10state_markov_decide():
    """
    Verify the exact finite tables that `decide +kernel` would check in Lean 4:
    A 10-state 1-step Markov graph ColState = {B0a, B0b, B1X, X00, H, M, J, T1, T2, T3}
    where every adjacent column pair (state(z), state(z+1)) satisfies adj(state(z), state(z+1)),
    yielding 34 length-5 paths, ALL of which satisfy good(False, hist5) == True,
    as well as the forward/backward injectivity readout lemmas on those 34 paths.
    """
    vec = dict(COL_TYPES)
    vec["B0a"] = COL_TYPES["B0"]
    vec["B0b"] = COL_TYPES["B0"]

    adj = {
        "B0a": ["B0b", "B1X"],
        "B0b": ["B0a"],
        "B1X": ["X00", "H"],
        "X00": ["T1"],
        "H":   ["M"],
        "M":   ["M", "J"],
        "J":   ["T1"],
        "T1":  ["T2"],
        "T2":  ["T3"],
        "T3":  ["B0a"],
    }

    paths5 = [
        (s0, s1, s2, s3, s4)
        for s0 in adj
        for s1 in adj[s0]
        for s2 in adj[s1]
        for s3 in adj[s2]
        for s4 in adj[s3]
    ]
    assert len(paths5) == 34, f"Expected 34 paths5, got {len(paths5)}"

    for p in paths5:
        h = "".join(vec[p[r]][r] for r in range(5))
        assert good(False, h), f"Lean Markov 5-path failed good: {p} -> {h}"

        # Forward readout lemma at Z = pos(i) - 1 (where p[4] = state(pos(i))):
        # Piece starts at pos(i) iff p[4] in {B0a (after B0b), X00, H}.
        # Specifically:
        #   - If p[3] == "B0b" and p[4] == "B0a" (start of B): parity must be False (white)
        #   - If p[3] == "B1X" and p[4] in ("X00", "H") (start of X_k): parity must be True (black)
        if p[3] == "B0b" and p[4] == "B0a":
            assert par(False, h) is False
        if p[3] == "B1X" and p[4] in ("X00", "H"):
            assert par(False, h) is True

        # Backward readout lemma inside X_k (k >= 1):
        # At Z = pos(i) + 2r - 1 (1 <= r <= k), p[3] == "M" and p[4] in ("M", "J"):
        # parity at row m - 1 must be False (white), stopping only at r = 0 (Z = pos(i) - 1, black)!
        if p[3] == "M" and p[4] in ("M", "J"):
            assert par(False, h) is False

    print("[PASS] Lean 4 `decide +kernel` 10-state 1-step Markov table (all 34 5-paths + injectivity parities) verified.")


if __name__ == "__main__":
    check_step_by_step_induction()
    check_seam_and_column_types()
    check_all_5_windows_and_controls()
    check_decoding_and_injectivity()
    check_context_free_tile_invariant()
    check_lean_10state_markov_decide()
    print("\nALL FINITE TABLE CHECKS PASSED.")
