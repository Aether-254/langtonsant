"""Independent plain-ant verification on a set of black squares (no shared code with react.rs).
Supports both standard local-model restart and ZERO-forced-turns plain ant (unforced=True).
Usage: python verify_plain.py CORNER PH_C IN_SPEC OUT_SPEC [LAPS] [UNFORCED=1]
  Example: python verify_plain.py VQjC0 0 none u7:0:19 100 1
  Example: python verify_plain.py QjC2 0 m:1:26 s96:1:22 100 1
"""
import os, sys

V = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
STEP = [(0, 1), (1, 0), (0, -1), (-1, 0)]
MULTI_LAP = "../multi_lap"
REPAIR_DIR = "../../emitters/repair"

J_W = [
    "RRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRLRRRRLLLLRLR",
    "RRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLR",
]
M_W = open(os.path.join(MULTI_LAP, "mover_words.txt")).read().split()
S96_W = open(os.path.join(MULTI_LAP, "step_words3.txt")).read().split()
S182_W = open(os.path.join(MULTI_LAP, "step_words4.txt")).read().split()
S468_W = open(os.path.join(MULTI_LAP, "step_words2.txt")).read().split()
S476_W = open(os.path.join(MULTI_LAP, "step_words.txt")).read().split()
U7_W = [
    "RRRLRLLLLRRRRLRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLRRRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR",
    "RRRLRLLLLRRRRLRLLLLRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLLRRLRLLRLRRRRLRRLLLLRRLLLLRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRRLLLLRRLLRLRLRRRRLLLLRLR",
]

DEFECTS = {
    "j": (J_W, (0, 2), 0),
    "jj": ([J_W[0] * 2, J_W[1] * 2], (0, 2), 0),
    "m": (M_W, (0, 4), -2),
    "s96": (S96_W, (0, 0), 2),
    "u7": (U7_W, (0, 0), 2),
    "s182": (S182_W, (0, 0), 2),
    "s468": (S468_W, (0, 0), 2),
    "s476": (S476_W, (0, 0), 2),
}

def walk(w, x=0, y=0, h=0):
    pts = []
    for ch in w:
        pts.append((x, y))
        h = (h + (3 if ch == "L" else 1)) & 3
        x += STEP[h][0]
        y += STEP[h][1]
    return pts, x, y, h

def split_v3(w):
    res = []
    i = 0
    last = 0
    v3 = V * 3
    while True:
        k = w.find(v3, i)
        if k < 0:
            break
        if k > last:
            res.append((w[last:k], last))
        j = k
        while w.startswith(V, j):
            j += 32
        i = last = j
    return res

def load_corners():
    cs = {}
    for line in open(os.path.join(REPAIR_DIR, "corners_2.txt")):
        q = line.strip().split()
        if len(q) >= 3 and q[1] == "concave":
            cs[q[0]] = q[2:]
    return cs

def parse_spec(s):
    if s in ("none", "-", ""):
        return []
    out = []
    for item in s.split(","):
        nm, ph, g = item.split(":")
        out.append((nm, int(ph), int(g)))
    return out

def verify_case(cname, ph_c, in_list, out_list, laps=100, unforced=True, kp=14, verbose=True):
    corners = load_corners()
    cw = corners[cname]
    p_c = len(cw)
    c_disp = [walk(w)[1:] for w in cw]
    dy_in = sum(walk(DEFECTS[nm][0][0])[2] for nm, _, _ in in_list)

    # Build lap-0 positions backward from corner (off=0 for all 362 corners)
    c_in = [0] * len(in_list)
    x_next = 0
    for idx in range(len(in_list) - 1, -1, -1):
        nm, ph, g = in_list[idx]
        ws, off, vx = DEFECTS[nm]
        dx0 = walk(ws[ph % 2])[1]
        start0 = x_next + 4 * g - dx0
        c_in[idx] = start0 - off[ph % 2]
        x_next = start0

    cy_out = [0] * len(out_list)
    y_prev = dy_in + c_disp[ph_c % p_c][1]
    for idx, (nm, ph, g) in enumerate(out_list):
        ws, off, vx = DEFECTS[nm]
        dx0 = walk(ws[ph % 2])[1]
        start0 = y_prev + 4 * g
        cy_out[idx] = start0 + off[ph % 2]
        y_prev = start0 - dx0

    # Use step-in of 10 per lap (equiv to 2 mod 4) if unforced so the clean wall has extra margin behind lap start
    step_in = 10 if unforced else 6
    xs_target = max(step_in * laps + 180, x_next + 180)
    xs0 = x_next + 4 * ((xs_target - x_next) // 4 + 1)
    ys_stop0 = max(step_in * laps + 180, y_prev + 180)
    ys_paint0 = ys_stop0 + 160

    # Paint kp laps into plain dict -> black set
    init = {}
    now = {}
    for m in range(kp):
        xs = xs0 - step_in * m
        x = xs
        y = 2 * m
        w = []
        for idx, (nm, ph, g) in enumerate(in_list):
            ws, off, vx = DEFECTS[nm]
            t = (m + ph) % 2
            a = c_in[idx] + vx * m + off[t]
            assert (x - a) % 4 == 0 and x >= a, ("in phase/gap", m, x, a)
            w.append(V * ((x - a) // 4))
            w.append(ws[t])
            _, dx, dy, _ = walk(ws[t])
            x = a + dx
            y += dy
        kc = (m + ph_c) % p_c
        ac = 2 * m
        assert (x - ac) % 4 == 0 and x >= ac, ("corner phase/gap", m, x, ac)
        w.append(V * ((x - ac) // 4))
        w.append(cw[kc])
        cur_y = y + c_disp[kc][1]
        for idx, (nm, ph, g) in enumerate(out_list):
            ws, off, vx = DEFECTS[nm]
            t = (m + ph) % 2
            b = cy_out[idx] - vx * m - off[t]
            assert (b - cur_y) % 4 == 0 and b >= cur_y, ("out phase/gap", m, b, cur_y)
            w.append(V * ((b - cur_y) // 4))
            w.append(ws[t])
            _, dx, _, _ = walk(ws[t])
            cur_y = b - dx
        need_y = ys_paint0 - step_in * m
        n_tail = max(4, (need_y - cur_y) // 4 + 4)
        w.append(V * n_tail)
        word = "".join(w)
        pts, _, _, _ = walk(word, xs, 2 * m, 0)
        for pt, ch in zip(pts, word):
            b = (ch == "L")
            if pt in now:
                assert now[pt] == b, ("paint conflict", m, pt)
            else:
                init[pt] = b
            now[pt] = not b

    # Build plain set of black squares
    black = {pt for pt, b in init.items() if b}

    # Plain Langton's ant simulation on `black` set!
    history = []
    for m in range(laps):
        x, y, h = xs0 - step_in * m, 2 * m, 0
        stop_y = ys_stop0 - step_in * m
        w = []
        pts = []
        n = 0
        while True:
            if not unforced and n < 96:
                if V[n & 31] == "L":
                    black.add((x, y))
                else:
                    black.discard((x, y))
            b = (x, y) in black
            if b:
                black.discard((x, y))
                h = (h + 3) & 3
                w.append("L")
            else:
                black.add((x, y))
                h = (h + 1) & 3
                w.append("R")
            pts.append((x, y))
            x += STEP[h][0]
            y += STEP[h][1]
            n += 1
            if y >= stop_y and n >= 96:
                tail = "".join(w[-64:])
                if any(tail == (V * 3)[s:s + 64] for s in range(32)):
                    break
            if n % 1024 == 0:
                if n > 1500 and w[-1144:-104] == w[-1040:]:
                    return False, f"HIGHWAY lap {m}", history
                if n > 100000:
                    return False, f"LIMIT lap {m}", history
        ws = "".join(w)
        if not ws.startswith(V * 3):
            return False, f"NO_V3_START lap {m}", history
        pcs = split_v3(ws)
        rec = []
        for pw, idx0 in pcs:
            net = (pw.count("R") - pw.count("L")) % 4
            rec.append((len(pw), net, pts[idx0], pw))
        history.append(rec)

    if verbose:
        print(f"VERIFIED {'UNFORCED' if unforced else 'FORCED'} {laps} laps | black0={len(init)} | {cname} ph_c={ph_c} in={in_list} out={out_list}")
        for m in [0, 1, 2] + list(range(max(3, laps - 4), laps)):
            print(f"  lap {m:3d}: {[(L, net, pos) for L, net, pos, _ in history[m]]}")
    return True, "ALIVE", history

if __name__ == "__main__":
    cname = sys.argv[1]
    ph_c = int(sys.argv[2])
    in_list = parse_spec(sys.argv[3])
    out_list = parse_spec(sys.argv[4])
    laps = int(sys.argv[5]) if len(sys.argv) > 5 else 100
    unforced = (sys.argv[6] != "0") if len(sys.argv) > 6 else True
    ok, msg, _ = verify_case(cname, ph_c, in_list, out_list, laps=laps, unforced=unforced)
    if not ok:
        print("FAILED:", msg)
        sys.exit(1)
