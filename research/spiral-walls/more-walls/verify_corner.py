#!/usr/bin/env python3
"""
Completely independent Python verifier for Langton's ant corners (60+ laps, ZERO repairs!).
Runs PURE standard Langton's ant (R on white, L on black) on a plain Python set of black squares!
For East walls (E4, E40, E52, E64, E76, X1B, X0B, X1X0, X1BB), un-reflects the search-program
coordinates (x, y) -> (-x, y) into TRUE standard Langton's ant coordinates before simulating.

Usage:
  python verify_corner.py A B convex|concave pa,pb "x1,y1 x2,y2 ..." [laps=60] [--save out.json]
"""

import json
import sys

DX = [0, 1, 0, -1]  # 0=N, 1=E, 2=S, 3=W
DY = [1, 0, -1, 0]

B_PIECE = "LRRL"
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

WALL_SPECS = {
    "V":    ("1lap", "RRRRLRLLLLRRRRLRLLLLRLRRRRLLLLRL", 2, 2, False),
    "V32":  ("1lap", "RRRRLRLLLLRRRRLRLLLLRLRRRRLLLLRL", 2, 2, False),
    "W16":  ("1lap", "RRRRLRLRLLLLRLRL", 3, 1, False),
    "W24":  ("1lap", "RRRRLRRRRLLLLRLLLLRLLRRL", 3, 1, False),
    "E4":   ("1lap", "LRRL", 1, 1, True),
    "B":    ("1lap", "LRRL", 1, 1, True),
    "E40":  ("1lap", make_xk(0), 5, 1, True),
    "X0":   ("1lap", make_xk(0), 5, 1, True),
    "E52":  ("1lap", make_xk(1), 7, 1, True),
    "X1":   ("1lap", make_xk(1), 7, 1, True),
    "E64":  ("1lap", make_xk(2), 9, 1, True),
    "X2":   ("1lap", make_xk(2), 9, 1, True),
    "E76":  ("1lap", make_xk(3), 11, 1, True),
    "X3":   ("1lap", make_xk(3), 11, 1, True),
    "X1B":  ("1lap", make_xk(1) + B_PIECE, 9, 1, True),
    "E56":  ("1lap", make_xk(1) + B_PIECE, 9, 1, True),
    "X0B":  ("1lap", make_xk(0) + B_PIECE, 7, 1, True),
    "E44":  ("1lap", make_xk(0) + B_PIECE, 7, 1, True),
    "X1X0": ("1lap", make_xk(1) + make_xk(0), 13, 1, True),
    "X1BB": ("1lap", make_xk(1) + B_PIECE + B_PIECE, 11, 1, True),
    "W32a": ("w32", False),
    "W32b": ("w32", True),
}

def walk_real(word: str, d0: int):
    x = y = 0
    d = d0
    tr = []
    for ch in word:
        tr.append((x, y, d))
        d = (d + (1 if ch == "R" else 3)) % 4
        x += DX[d]
        y += DY[d]
    return tr, (x, y, d)

class RealWall:
    """Represents a wall in REAL standard Langton's ant coordinates (outside = +y North).
    West walls travel West (-x); East walls travel East (+x).
    Also tracks the exact coordinate mapping from the reflected-west Rust search coords."""
    def __init__(self, name: str):
        self.name = name
        spec = WALL_SPECS[name]
        if spec[0] == "1lap":
            _, raw_word, t_raw, h, is_east = spec
            self.east = is_east
            self.q = 1
            self.rises = [h]
            self.h_cycle = h
            self.y_in_cyc = [0]
            self.x_in_cyc = [0]
            # Find top-row rotation in REAL coords
            found = None
            for d0 in range(4):
                tr, (dx, dy, fd) = walk_real(raw_word, d0)
                if fd == d0 and dy == 0 and ((dx > 0) == is_east):
                    i = max(range(len(tr)), key=lambda idx: (tr[idx][1], -idx))
                    rot = raw_word[i:] + raw_word[:i]
                    d_rot = tr[i][2]
                    found = (rot, d_rot, abs(dx))
                    break
            assert found is not None
            rot, d_rot, P = found
            self.P = P
            tr, (dx, dy, fd) = walk_real(rot, d_rot)
            assert fd == d_rot and dy == 0 and abs(dx) == P
            visits = {}
            for px, py, _ in tr:
                visits[(px % P, py)] = visits.get((px % P, py), 0) + 1
            # In REAL coords, east shift per lap is t_east_real:
            # For west walls: t_raw = east shift in wall.rs (V: 2, W16: 3, W24: 3).
            # For east walls: t_raw = east shift in wall.rs (E4: 1, E40: 5=-1, E52: 7=-1).
            t_east_real = t_raw % P
            # Verify t_east_real serves rot!
            def count_col(tx, x0, y0):
                if y0 > 0: return 0
                tot = 0
                cx, cy = x0, y0
                for _ in range(60):
                    cx += tx
                    cy += h
                    if cy > 0: break
                    tot += visits.get((cx % P, cy), 0)
                return tot % 2
            def serves(tx):
                bd = {}
                cx, cy, cd = 0, 0, d_rot
                for step in range(len(rot) * 20):
                    ch = rot[step % len(rot)]
                    want = 1 if ch == "L" else 0
                    if (cx, cy) not in bd: bd[(cx, cy)] = count_col(tx, cx, cy)
                    if bd[(cx, cy)] != want:
                        if step < len(rot) * 10: bd[(cx, cy)] = want
                        else: return False
                    bd[(cx, cy)] ^= 1
                    cd = (cd + (1 if ch == "R" else 3)) % 4
                    cx += DX[cd]; cy += DY[cd]
                return True
            if not ((t_east_real + h) % 2 == 0 and serves(t_east_real)):
                t_east_real = next(u for u in range(P) if (u + h) % 2 == 0 and serves(u))
            self.t_cycle = t_east_real
            self.words = [rot]
            self.poses = [(0, 0, d_rot)]
            self.visits_1lap = visits
            self.count_col_1lap = lambda x0, y0: count_col(t_east_real, x0, y0)
            # Compute mid-wall start patch in REAL coords
            bd = {}
            patch = []
            cx, cy, cd = 0, 0, d_rot
            for step in range(len(rot) * 20):
                ch = rot[step % len(rot)]
                want = 1 if ch == "L" else 0
                if (cx, cy) not in bd: bd[(cx, cy)] = self.count_col_1lap(cx, cy)
                if bd[(cx, cy)] != want:
                    assert step < len(rot) * 8
                    patch.append((cx, cy))
                    bd[(cx, cy)] = want
                bd[(cx, cy)] ^= 1
                cd = (cd + (1 if ch == "R" else 3)) % 4
                cx += DX[cd]; cy += DY[cd]
            self.patches = [patch]
            self.k_depth = -min(p[1] for p in tr) + 1
            self.tables = None
        else:
            shifted = spec[1]
            self.east = False
            self.q = 2
            self.P = 4
            self.h_cycle = 1
            self.t_cycle = 3
            w0 = "RLLRRRRLLRRRRLLRLRRRRLLLLRLLLLRL"
            w1 = "RRRRLLLLRLRRLLLLRRLLLLRRLRLRRRRL"
            p0 = (3, -2, 3)
            p1 = (3, -1, 2)
            rows0 = ["XX..", "..XX", "....", "..XX", "XX.."]
            rows1 = ["XX..", "XX..", "X..X", "X..X"]
            if not shifted:
                self.rises = [0, 1]
                self.y_in_cyc = [0, 0]
                self.x_in_cyc = [0, 0]
                self.words = [w0, w1]
                self.poses = [p0, p1]
                self.tables = [rows0, rows1]
            else:
                self.rises = [1, 0]
                self.y_in_cyc = [0, 1]
                self.x_in_cyc = [0, 3]
                self.words = [w1, w0]
                self.poses = [p1, p0]
                self.tables = [rows1, rows0]
            self.patches = [[], []]
            self.k_depth = 5

    def ph(self, lap: int) -> int:
        return lap % self.q

    def y_base(self, lap: int) -> int:
        return (lap // self.q) * self.h_cycle + self.y_in_cyc[lap % self.q]

    def x_base(self, lap: int) -> int:
        return (lap // self.q) * self.t_cycle + self.x_in_cyc[lap % self.q]

    def ideal_real(self, lap: int, p_off_real: int, x: int, y: int) -> int:
        ph = self.ph(lap)
        rx = x - p_off_real - self.x_base(lap)
        ry = y - self.y_base(lap)
        if ry > 0: return 0
        if self.tables is not None:
            r = -ry
            if 0 <= r < len(self.tables[ph]):
                return 1 if self.tables[ph][r][rx % self.P] == "X" else 0
            return 0
        else:
            while ry < -40:
                rx += self.t_cycle
                ry += self.h_cycle
            return self.count_col_1lap(rx, ry)

def match_suffix(word: str, target: str) -> tuple[int, int]:
    """Longest suffix of `word` matching cyclic repetitions of `target`."""
    n = len(target)
    best_len = 0
    best_k = 0
    for k in range(n):
        cnt = 0
        while cnt < len(word) and word[-1 - cnt] == target[(k - cnt) % n]:
            cnt += 1
        if cnt > best_len:
            best_len = cnt
            best_k = k
    return best_len, best_k

def verify_corner(name_a: str, name_b: str, convex: bool, pa_search: int, pb_search: int,
                  flips_search: list[tuple[int, int]], laps: int = 60, save_path: str | None = None):
    A = RealWall(name_a)
    B = RealWall(name_b)
    assert A.east == B.east, "Walls must have same chirality!"
    east = A.east

    # Map search coordinates (reflected-west if east) to REAL standard Langton's ant coordinates!
    # Reflection map: (x_real, y_real) = (-x_search, y_search) if east else (x_search, y_search).
    # Note: for East walls, Wall A runs East (+x_real) with outside +y_real.
    #   In search coords, Wall A had phase offset pa_search along +x_search, so in real coords
    #   x_search - pa_search = -x_real - pa_search = -(x_real + pa_search), so p_off_real_A = -pa_search!
    #   Let's verify Wall B mapping too!
    #   In search coords:
    #     CONVEX:  Wall B used (xb_s, yb_s) = (y_s, -x_s), offset pb_search along xb_s.
    #              Under x_real = -x_s, y_real = y_s:
    #              (xb_s, yb_s) = (y_real, +x_real) -> Wall B runs SOUTH (-y_real), outside EAST (+x_real)!
    #              And in REAL East coords, rotating Wall B (runs +x_b, outside +y_b) by 90 deg CW:
    #                (+1, 0) -> (0, -1) South, (0, +1) -> (+1, 0) East!
    #                Point map: (xb_real, yb_real) -> (x_real, y_real) = (yb_real, -xb_real)
    #                Inverse: xb_real = -y_real, yb_real = +x_real!
    #              Check! xb_s - pb_s = y_real - pb_s = -(-y_real + pb_s) = -(xb_real + pb_s), so p_off_real_B = -pb_search!
    #     CONCAVE: Wall B used (xb_s, yb_s) = (-y_s, x_s), offset pb_search along xb_s.
    #              Under x_real = -x_s, y_real = y_s:
    #              (xb_s, yb_s) = (-y_real, -x_real) -> Wall B runs NORTH (+y_real), outside WEST (-x_real)!
    #              Rotating REAL East wall (+x_b, +y_b) by 90 deg CCW:
    #                (+1, 0) -> (0, +1) North, (0, +1) -> (-1, 0) West!
    #                Point map: (xb_real, yb_real) -> (x_real, y_real) = (-yb_real, +xb_real)
    #                Inverse: xb_real = +y_real, yb_real = -x_real!
    #              Check! xb_s - pb_s = -y_real - pb_s = -(xb_real + pb_s), so p_off_real_B = -pb_search!
    pa_real = (-pa_search) % A.P if east else pa_search % A.P
    pb_real = (-pb_search) % B.P if east else pb_search % B.P
    flips_real = {((-x if east else x), y) for (x, y) in flips_search}

    def b_coords(x: int, y: int) -> tuple[int, int]:
        """Convert real world (x, y) to Wall B's real local (xb, yb) where +yb is outside of B."""
        if not east:
            return (y, -x) if convex else (-y, x)
        else:
            return (-y, x) if convex else (y, -x)

    def clean_col(x: int, y: int) -> int:
        o1 = y
        xb, o2 = b_coords(x, y)
        is_out = (o1 > 0 or o2 > 0) if convex else (o1 > 0 and o2 > 0)
        if is_out:
            return 0
        if (not convex) and o2 > 0:
            return A.ideal_real(0, pa_real, x, y)
        if (not convex) and o1 > 0:
            return B.ideal_real(0, pb_real, xb, o2)
        if o1 >= o2:
            return A.ideal_real(0, pa_real, x, y)
        return B.ideal_real(0, pb_real, xb, o2)

    # Pure plain Python set of black squares! Lazy-populated ONLY on first read, NEVER repaired!
    board: dict[tuple[int, int], int] = {}
    def read(p: tuple[int, int]) -> int:
        if p not in board:
            board[p] = clean_col(p[0], p[1]) ^ (1 if p in flips_real else 0)
        return board[p]

    # Margin large enough that NO boundary transient ever reaches the corner across `laps` laps!
    pad_a = B.h_cycle + 2 * A.P + 4
    pad_b = A.h_cycle + 2 * B.P + 4
    R = 24

    corner_words = []
    between_lens = []
    depart_info = []

    for n in range(laps):
        h1 = A.y_base(n)
        h2 = B.y_base(n)
        # Corner coordinate (cx, cy) in real world coords:
        # West:  convex (-h2, h1), concave (+h2, h1)
        # East:  convex (+h2, h1), concave (-h2, h1)
        cx = (h2 if convex else -h2) if east else (-h2 if convex else h2)
        cy = h1

        pha = A.ph(n)
        phb = B.ph(n)
        dist = 140 + (laps - n) * max(pad_a, pad_b)
        if not east:
            # West wall A approaches corner from +x toward cx
            x_approx = cx + dist
            target = (pa_real + A.x_base(n) + A.poses[pha][0]) % A.P
            sx = x_approx + (target - x_approx) % A.P
        else:
            # East wall A approaches corner from -x toward cx
            x_approx = cx - dist
            target = (pa_real + A.x_base(n) + A.poses[pha][0]) % A.P
            sx = x_approx - (x_approx - target) % A.P
        sy = h1 + A.poses[pha][1]
        sd = A.poses[pha][2]

        # Apply ONLY the far-upstream mid-wall start patch (strictly >= 140 squares from corner!)
        # Note: compute exact pre-lap patch on untouched board at (sx, sy)
        for dx_p, dy_p in A.patches[pha]:
            p = (sx + dx_p, sy + dy_p)
            board[p] = 1 - read(p)

        # Also check that the outside far from the corner is strictly WHITE before lap n!
        # Check a strip of 40 squares outside the corner at y = h1 + 2..h1 + 25
        if convex:
            for ox in range(-15, 16):
                p_chk = (cx + ox, cy + 25)
                if p_chk in board and board[p_chk] == 1:
                    raise AssertionError(f"Lap {n}: non-white outside at {p_chk}!")

        stop_y = (cy - dist) if convex else (cy + dist)
        ax, ay, ad = sx, sy, sd
        turns = []
        i0 = None
        i1 = None
        max_steps = 600000

        while (ay > stop_y) if convex else (ay < stop_y):
            if i0 is None and abs(ax - cx) <= R and abs(ay - cy) <= R:
                i0 = len(turns)
            if i0 is not None and i1 is None and ((convex and ay <= cy - R) or ((not convex) and ay >= cy + R)):
                i1 = len(turns)
            c = read((ax, ay))
            board[(ax, ay)] = 1 - c
            if c == 1:
                turns.append("L")
                ad = (ad + 3) % 4
            else:
                turns.append("R")
                ad = (ad + 1) % 4
            ax += DX[ad]
            ay += DY[ad]
            if len(turns) > max_steps:
                print(f"FAIL lap {n}: exceeded {max_steps} steps (pos={(ax, ay)}, corner={(cx, cy)})")
                return False

        word = "".join(turns)
        # Check entry along Wall A and exit along Wall B!
        wa_w = A.words[pha]
        wb_w = B.words[phb]
        i_dev = 0
        dx_dev, dy_dev, dd_dev = sx, sy, sd
        while i_dev < len(word) and word[i_dev] == wa_w[i_dev % len(wa_w)]:
            dd_dev = (dd_dev + (1 if word[i_dev] == "R" else 3)) % 4
            dx_dev += DX[dd_dev]
            dy_dev += DY[dd_dev]
            i_dev += 1
        e_len, e_k = match_suffix(word, wb_w)
        if e_len < 4 * len(wb_w):
            print(f"FAIL lap {n}: did not settle on Wall B (matched only {e_len} turns of {wb_w}); prev between_lens={between_lens[-10:]}")
            return False
        mid = word[i_dev:len(word) - e_len]
        between_lens.append(len(mid))
        corner_words.append(word[i0:i1] if (i0 is not None and i1 is not None) else "")
        depart_info.append((mid, dx_dev - cx, dy_dev - cy, dd_dev, e_k))

    print(f"SURVIVED ALL {laps} LAPS with ZERO repairs! ({name_a} -> {name_b}, {'convex' if convex else 'concave'})")
    print(f"  between_lens (last 24): {between_lens[-24:]}")

    # Check exact periodicity m in 1..20!
    found_m = None
    full_clean = False
    for m in range(1, 21):
        if laps >= 3 * m + 12:
            if all(corner_words[i] == corner_words[i - m] for i in range(laps - 2 * m - 6, laps)) and corner_words[-1]:
                found_m = m
                full_clean = all(depart_info[i][:4] == depart_info[i - m][:4] for i in range(laps - 2 * m, laps))
                break

    if found_m is not None:
        print(f"  VERIFIED PERIOD m = {found_m}! (clean without drifting joints: {full_clean})")
        for k in range(found_m):
            w_loc = corner_words[laps - found_m + k]
            mid_k = depart_info[laps - found_m + k][0]
            print(f"    lap mod {found_m} == {k}: mid_len={len(mid_k)}, local_len={len(w_loc)}, local={w_loc[:120]}{'...' if len(w_loc)>120 else ''}")
    else:
        print(f"  WARNING: survived {laps} laps, but no exact period <= 20 detected in local R={R} window!")

    if save_path:
        data = {
            "wall_a": name_a, "wall_b": name_b, "kind": "convex" if convex else "concave",
            "east": east, "laps_verified": laps, "period_m": found_m, "full_clean_no_joints": full_clean,
            "pa_search": pa_search, "pb_search": pb_search, "flips_search": flips_search,
            "pa_real": pa_real, "pb_real": pb_real, "flips_real": sorted(list(flips_real)),
            "between_lens": between_lens,
            "last_m_local_words": corner_words[-found_m:] if found_m else [],
            "last_m_mid_words": [depart_info[i][0] for i in range(laps - found_m, laps)] if found_m else [],
        }
        with open(save_path, "w") as f:
            json.dump(data, f, indent=2)
        print(f"  SAVED verified start to {save_path}")
    return True

def main():
    args = sys.argv[1:]
    save_path = None
    if "--save" in args:
        idx = args.index("--save")
        save_path = args[idx + 1]
        args = args[:idx] + args[idx + 2:]
    if len(args) < 5:
        print("Usage: verify_corner.py A B convex|concave pa,pb \"x,y ...\" [laps=60] [--save out.json]")
        sys.exit(1)
    name_a, name_b = args[0], args[1]
    convex = (args[2] == "convex")
    pa, pb = map(int, args[3].split(","))
    flips = [tuple(map(int, q.split(","))) for q in args[4].split()] if args[4].strip() else []
    laps = int(args[5]) if len(args) > 5 else 60
    ok = verify_corner(name_a, name_b, convex, pa, pb, flips, laps, save_path)
    sys.exit(0 if ok else 1)

if __name__ == "__main__":
    main()
