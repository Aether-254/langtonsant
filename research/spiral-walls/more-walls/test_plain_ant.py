#!/usr/bin/env python3
"""
Plain Langton's ant simulation test for infinite-alphabet walls over {B} U {X_k : 0 <= k <= 8}.

Uses a plain ant on a set of black (x, y) squares, completely separate from any search code.
No board edits are performed between laps: L_laps left-guard B pieces allow the plain ant to run
across the entire random message strip for >= 20 laps on the raw board left by the previous lap.
"""

import random


def word_of(piece) -> str:
    if piece == "B":
        return "LRRL"
    kind, k = piece
    assert kind == "X" and k >= 0
    return (
        "RRRRL"
        + "RRLL" * k
        + "RRRR"
        + "LLRR" * k
        + "LLLL"
        + "RRLL" * k
        + "RLLRRRRLLRLRRRRLLLLRLLRLRRL"
    )


def width_of(piece) -> int:
    return 2 if piece == "B" else 6 + 2 * piece[1]


def tile_blacks(piece, x0: int, y0: int):
    """Initial black squares of `piece` starting at (x0, y0) before a lap."""
    if piece == "B":
        return {(x0, y0), (x0 + 1, y0)}
    _, k = piece
    pts = {
        (x0 + 2 * k + 1, y0 + 2), (x0 + 2 * k + 2, y0 + 2),
        (x0 + 2 * k + 2, y0 + 1), (x0 + 2 * k + 3, y0 + 1),
        (x0 + 2 * k + 4, y0),     (x0 + 2 * k + 5, y0),
        (x0 + 2 * k + 3, y0 - 1), (x0 + 2 * k + 4, y0 - 1),
    }
    for u in range(1, 2 * k + 1):
        pts.add((x0 + u, y0))
    return pts


def run_plain_ant(black: set, x: int, y: int, dx: int, dy: int, steps: int):
    """Plain Langton's ant on a set of black squares: R on white, L on black, flip, step."""
    turns = []
    for _ in range(steps):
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
    return "".join(turns), (x, y, dx, dy)


def build_strip_board(full_seq):
    """Lay down initial board at lap 0 for a finite sequence of pieces starting at x = 0, y = 0."""
    black = set()
    starts = []
    x = 0
    for p in full_seq:
        starts.append(x)
        black |= tile_blacks(p, x, 0)
        x += width_of(p)
    starts.append(x)
    return black, starts


def verify_sequence_plain_ant(msg_seq, laps: int = 25) -> bool:
    """
    Simulate `laps` full laps over `msg_seq` with a plain ant on a single persistent `black` set.
    Prepends `laps` guard pieces of B on the left so zero manual board edits occur between laps.
    """
    assert laps >= 20
    guard = ["B"] * laps
    full_seq = guard + list(msg_seq)
    black, starts = build_strip_board(full_seq)

    msg_x_start_0 = starts[laps]
    msg_x_end_0 = starts[-1]

    # Snapshot initial active band [msg_x_start_0, msg_x_end_0 - 1] x [-1, 3] for message
    init_msg_band = {
        (ax - msg_x_start_0, ay)
        for ax in range(msg_x_start_0, msg_x_end_0)
        for ay in range(-1, 4)
        if (ax, ay) in black
    }

    expected_msg_turns = "".join(word_of(p) for p in msg_seq)
    msg_step_len = len(expected_msg_turns)

    total_steps = 0
    for m in range(laps):
        # Before lap m, verify ALL squares strictly above row m + 2 are white!
        for (_, by) in black:
            if by > m + 2:
                return False

        # Start plain ant at guard piece index `m` (so `laps - m` guard B's remain on lap m)
        start_col = starts[m] - m
        guard_steps = 4 * (laps - m)
        lap_steps = guard_steps + msg_step_len

        turns, end_pose = run_plain_ant(black, start_col, m, 1, 0, lap_steps)
        total_steps += lap_steps

        # 1. Check end pose at end of message strip on lap m
        if end_pose != (msg_x_end_0 - m, m, 1, 0):
            return False

        # 2. Check guard turns and exact message turns
        if turns[:guard_steps] != "LRRL" * (laps - m):
            return False
        if turns[guard_steps:] != expected_msg_turns:
            return False

        # 3. Check that the active band of the message for lap m + 1
        #    ([msg_x_start_0 - (m + 1), msg_x_end_0 - 1 - (m + 1)] x [m, m + 4])
        #    is IDENTICAL to init_msg_band shifted by (-(m + 1), +(m + 1))!
        #    Note: the very last column of msg_seq (msg_x_end_0 - 1 - m, which becomes u_new = width)
        #    is OUTSIDE [msg_x_start_0 - (m + 1), msg_x_end_0 - 1 - (m + 1)]!
        cur_msg_band = {
            (ax - (msg_x_start_0 - (m + 1)), ay - (m + 1))
            for ax in range(msg_x_start_0 - (m + 1), msg_x_end_0 - (m + 1))
            for ay in range(m, m + 5)
            if (ax, ay) in black
        }
        if cur_msg_band != init_msg_band:
            return False

        # 4. Also check that the wake left behind at row y = m - 1 across [msg_x_start_0 - m, msg_x_end_0 - 2 - m]
        #    agrees with the previous lap's wake shifted by (-1, +1) (for m >= 1)
        if m >= 1:
            for ax in range(msg_x_start_0 - m, msg_x_end_0 - 1 - m):
                if ((ax, m - 1) in black) != ((ax + 1, m - 2) in black):
                    return False

    return True


def main():
    alphabet = ["B"] + [("X", k) for k in range(9)]  # B and X_0 .. X_8

    # 1. Positive controls (known Lean-proved {X_0, B} walls: E4, E40, E44, and random {X_0, B})
    assert verify_sequence_plain_ant(["B"] * 20, laps=25), "Control E4 failed!"
    assert verify_sequence_plain_ant([("X", 0)] * 15, laps=25), "Control E40 failed!"
    assert verify_sequence_plain_ant([("X", 0), "B"] * 12, laps=25), "Control E44 failed!"
    print("[PASS] Positive controls (Lean-proved E4, E40, E44 over 25 laps) passed.")

    # 2. Negative control: flip ONE square in the middle of a message board and verify plain ant fails
    bad_msg = [("X", 3), "B", ("X", 5), ("X", 0), "B"]
    guard = ["B"] * 25
    full_seq = guard + bad_msg
    black_bad, starts_bad = build_strip_board(full_seq)
    flip_pt = (starts_bad[27] + 2, 0)
    if flip_pt in black_bad:
        black_bad.remove(flip_pt)
    else:
        black_bad.add(flip_pt)
    expected_bad = "LRRL" * 25 + "".join(word_of(p) for p in bad_msg)
    turns_bad, _ = run_plain_ant(black_bad, 0, 0, 1, 0, len(expected_bad))
    assert turns_bad != expected_bad, "Negative control failed: flipped square was not detected!"
    print("[PASS] Negative control (1 flipped square breaks turn word immediately) passed.")

    # 3. Deterministic structured & extremal sequences with k up to 8 (25 laps each)
    structured = [
        [("X", k) for k in range(9)] + [("X", k) for k in range(8, -1, -1)],
        [("X", 8)] * 15,
        [("X", 8), "B"] * 15,
        [("X", 8), ("X", 7), ("X", 0), "B", "B", ("X", 6), ("X", 1), ("X", 8), "B", ("X", 4)],
    ]
    for idx, seq in enumerate(structured):
        assert verify_sequence_plain_ant(seq, laps=25), f"Structured test {idx} failed!"
    print(f"[PASS] {len(structured)} structured/extremal sequences (k up to 8, 25 laps) passed.")

    # 4. Random sequences with k up to 8: 25 trials x 40 pieces x 25 laps
    rng = random.Random(20261227)
    num_trials = 25
    seq_len = 40
    laps = 25
    for t in range(num_trials):
        seq = [rng.choice(alphabet) for _ in range(seq_len)]
        assert verify_sequence_plain_ant(seq, laps=laps), f"Random trial {t} failed!"

    print(
        f"[PASS] All {num_trials} random sequences of {seq_len} pieces from {{B, X_0..X_8}} "
        f"ran {laps} laps by plain ant with exact turn words, white outside, and (-1, 1) board shift!"
    )


if __name__ == "__main__":
    main()
