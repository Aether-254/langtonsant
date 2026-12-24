"""Plain simulation: a joint carried into the 137-step corner (needs T_2888.txt here)."""
V = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
D = [(0, 1), (1, 0), (0, -1), (-1, 0)]


def run(joint, steps, shift=0):
    rows = open("T_2888.txt").read().split("\n")
    r, x, h = map(int, rows[0].split())
    y = -r
    g = {(j, -i) for i, l in enumerate(rows[1:]) for j, ch in enumerate(l) if ch == "X"}
    word = []
    for n, flips in [(200000, [(255, -237), (257, -237), (258, -234)]), (285826, [(297, -240), (297, -236), (298, -236)]),
                     (150000, joint), (steps, [])]:
        word = []
        for _ in range(n):
            if (x, y) in g:
                g.discard((x, y)); h = (h + 3) % 4; word.append("L")
            else:
                g.add((x, y)); h = (h + 1) % 4; word.append("R")
            x += D[h][0]; y += D[h][1]
        g ^= set(flips)
    w = "".join(word)
    odd, i, last = [], 0, None
    while (i := w.find(V * 3, i)) >= 0:
        if last is not None and i - last not in (303, 49, 363, 137):
            odd.append(i - last)
        while w[i:i + 32] == V:
            i += 32
        last = i
    return odd, w[-3120:-104] == w[-3016:]


if __name__ == "__main__":
    for name, joint in [("none", []), ("incoming wall", [(315, -321), (317, -321), (318, -318)]),
                        ("outgoing wall", [(378, -251), (378, -249), (381, -252)])]:
        odd, highway = run(joint, 900000)
        print(name, "| highway:", highway, "| odd words:", odd[:8], "...", odd[-10:])
