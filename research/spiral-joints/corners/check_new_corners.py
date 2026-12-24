"""Plain simulation: a joint carried into the 27- and 57-step corners. Squares are (row, column)."""
V = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
D = [(-1, 0), (0, 1), (1, 0), (0, -1)]


def run(board, warm, joint, steps):
    rows = open(board).read().split("\n")
    r, c, h = map(int, rows[0].split())
    g = {(i, j) for i, l in enumerate(rows[1:]) for j, ch in enumerate(l) if ch == "X"}
    for n, flips in [(warm, joint), (steps, [])]:
        word = []
        for _ in range(n):
            if (r, c) in g:
                g.discard((r, c)); h = (h + 3) % 4; word.append("L")
            else:
                g.add((r, c)); h = (h + 1) % 4; word.append("R")
            r += D[h][0]; c += D[h][1]
        g ^= set(flips)
    w = "".join(word)
    odd, i, last = [], 0, None
    while (i := w.find(V * 3, i)) >= 0:
        if last is not None and i - last not in (303, 333, 27, 57):
            odd.append(i - last)
        while w[i:i + 32] == V:
            i += 32
        last = i
    return odd, w[-3120:-104] == w[-3016:]


if __name__ == "__main__":
    for board, warm, joint in [("B27_w30", 200000, []), ("B27_w30", 200000, [(106, 185), (107, 188), (108, 186)]),
                               ("B27_w30", 200000, [(38, 130), (39, 128), (41, 129)]), ("B57_w30", 204000, []),
                               ("B57_w30", 204000, [(116, 187), (117, 190), (118, 188)]),
                               ("B57_w30", 204000, [(43, 131), (44, 129), (46, 130)])]:
        odd, highway = run("boards/" + board + ".txt", warm, joint, 700000)
        print(board, joint, "| highway:", highway, "| odd words:", odd[:6], "...", odd[-9:])
