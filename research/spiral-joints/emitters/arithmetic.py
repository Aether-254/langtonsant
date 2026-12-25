"""Which periodic emitters are allowed?   python3 arithmetic.py
Convex corner between two V walls: first wall A (travel -x, outside +y), then wall B (travel -y, outside -x).
Marks = squares where the ant starts a V. Facts used (see README): in one lap the marks of a clean stretch move by (2 mod 4, +2)
along/outwards; behind a defect they are displaced by the defect: fixed joint (-6,0), moving joint (-9,-1) or (-13,-1)
(travel, outwards; given for travel -x).
An emitter repeats every m laps, shifted by T, and leaves in that time a fixed joints on A, b fixed and c moving joints on B."""
def allowed(a, b, c, m):
    # marks next to the corner, A side: shift along x, y    (x only mod 4)
    ax, ay = 2 * m - 6 * a, 2 * m
    # B side: far marks move by (-2m, 2m mod 4); near marks = far marks minus the joints between them.
    # rotate the displacements by a quarter turn to the left: (dx,dy) -> (-dy,dx)
    bx, by = -2 * m - c * 1, 2 * m - b * -6 - c * -9
    # one T for both: Tx = bx exactly, Ty = ay exactly, the other coordinate mod 4
    return (ax - bx) % 4 == 0 and (by - ay) % 4 == 0, (bx, ay)
if __name__ == "__main__":
    rows = {}
    for a in range(5):
        for b in range(5):
            for c in range(5):
                ok = [m for m in range(1, 13) if allowed(a, b, c, m)[0]]
                assert ok in ([], list(range(1, 13)))       # never depends on m
                if ok and a + b + c: rows[a, b, c] = 1
    print("allowed (a, b, c), up to 4 each:", sorted(rows, key=lambda t: (sum(t), t)))
    for (a, b, c) in sorted(rows, key=lambda t: (sum(t), t))[:8]:
        # room: from cycle to cycle the corner goes on by 2m+c along A and 2m along B. A fixed joint takes 6 squares. Moving joints also run
        # away by 2 squares per lap, so they get 4m squares per cycle; one takes 9 and 13 squares in turn, 11 on average.
        if b and c: print(f"a={a} b={b} c={c}: moving joints run into the fixed joints left before them on B"); continue
        m = next(m for m in range(1, 99) if 2 * m + c >= 6 * a and 2 * m >= 6 * b and 4 * m >= 11 * c)
        print(f"a={a} b={b} c={c}: at least {m} laps per cycle, {m/(a+b+c):.2f} per joint")
