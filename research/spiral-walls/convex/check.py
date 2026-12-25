"""Second program for corners that tree.rs reports. It shares no code with it and repairs nothing.

    python3 check.py A B pa,pb "x,y x,y ..." [laps]

Two clean half-infinite walls are built from the turn words. The listed squares are flipped. Every lap starts by hand on wall A,
a little closer to the corner than the lap before, and stops on wall B, a little closer as well, so that it only uses squares
that earlier laps really left. Prints the number of turns between the two clean walls, lap by lap, and the turns less than 20 squares from the
corner if they repeat after at most 12 laps.
"""
import sys
STEP = [(0, 1), (1, 0), (0, -1), (-1, 0)]
# turn word, rows per lap, shift per lap along the wall, True if white turns the ant to the left (mirror image)
WALLS = {"V32": ("RRRRLRLLLLRRRRLRLLLLRLRRRRLLLLRL", 2, 2, 0), "W16": ("RRRRLRLRLLLLRLRL", 1, 3, 0), "W24": ("RRRRLRRRRLLLLRLLLLRLLRRL", 1, 3, 0),
         "W48": ("RRRRLRRRRLLLLRLRRRRLRRLRRLRRLLRRRRLLRRLLLLRRLLRL", 4, 2, 0), "L20a": ("RRRRLRRRRLLLLRLLLLRL", 3, 1, 0), "L20b": ("RRRRLRRRRLRLLLLRLLLL", 1, 1, 0),
         "E4": ("RRLL", 1, 1, 1), "E40": ("RRRRLRRRRLLLLRLLRRRRLLRLRRRRLLLLRLLRLRRL", 1, 1, 1), "E48": ("RRRRLLRLRRRRLLLLRLRRLLLLRRLRRRRLLLLRLRRRRLLLLRLL", 1, 1, 1)}


def walk(word, d):
    x = y = 0; out = []
    for c in word:
        out.append((x, y, d)); d = (d + (1 if c == "R" else 3)) % 4; x += STEP[d][0]; y += STEP[d][1]
    return out, (x, y, d)


class Wall:
    def __init__(self, name):
        word, self.h, self.t, self.mirror = WALLS[name]
        if self.mirror: word = word.translate(str.maketrans("RL", "LR"))
        for d in range(4):
            tr, end = walk(word, d)
            if end[0] < 0 and end[1] == 0 and end[2] == d: break
        i = max(range(len(tr)), key=lambda i: (tr[i][1], -i)); d0 = tr[i][2]; self.word = word[i:] + word[:i]
        self.track, end = walk(self.word, d0); self.s = -end[0]; self.d = d0; self.visits = {}
        for x, y, _ in self.track: self.visits[x % self.s, y] = self.visits.get((x % self.s, y), 0) + 1
        self.low = min(y for _, y, _ in self.track)

    def black(self, x, y):  # after all earlier laps
        n = 0; j = 1
        while y + j * self.h <= 0:
            n += self.visits.get(((x + j * self.t) % self.s, y + j * self.h), 0); j += 1
        return n % 2


R = 20


def main():
    A, B = Wall(sys.argv[1]), Wall(sys.argv[2]); pa, pb = map(int, sys.argv[3].split(","))
    flips = {tuple(map(int, q.split(","))) for q in sys.argv[4].split()} if sys.argv[4] else set(); laps = int(sys.argv[5]) if len(sys.argv) > 5 else 40
    board = {}
    def read(p):
        if p not in board:
            x, y = p; board[p] = (0 if y > 0 or x < 0 else A.black(x - pa, y) if y >= -x else B.black(y - pb, -x)) ^ (p in flips)
        return board[p]
    pada, padb = B.h + 2 * A.s, A.h + 2 * B.s; res = []; words = []
    for n in range(laps):
        x = -n * B.h + 160 + (laps - n) * pada; x += (pa + n * A.t - x) % A.s; y = n * A.h; d = A.d; stop = n * A.h - 160 - (laps - n) * padb
        # the start of a lap: colours that the earlier part of the same lap would have left
        want = {}; px, py, pd = x, y, d
        for i in range(20 * len(A.word)):
            c = A.word[i % len(A.word)]; w = int((c == "L") != bool(A.mirror)); now = want.get((px, py))
            if now is None:
                want[px, py] = w; now = w
                if i < 8 * len(A.word): board[px, py] = w if read((px, py)) != w else board[px, py]
            assert now == w; want[px, py] = 1 - w; pd = (pd + (1 if c == "R" else 3)) % 4; px += STEP[pd][0]; py += STEP[pd][1]
        x0, y0 = x, y; word = []; i0 = None; i1 = None
        while y > stop:
            if i0 is None and x <= -n * B.h + R: i0 = len(word)
            if i1 is None and y <= n * A.h - R: i1 = len(word)
            c = read((x, y)); board[x, y] = 1 - c; r = c == A.mirror; word.append("R" if r else "L"); d = (d + (1 if r else 3)) % 4; x += STEP[d][0]; y += STEP[d][1]
            if len(word) > 400000: print("lap", n, "does not end"); return
        word = "".join(word); words.append(word[i0:i1]); i = 0; cx, cy, cd = x0, y0, A.d
        while i < len(word) and word[i] == A.word[i % len(A.word)]:
            cd = (cd + (1 if word[i] == "R" else 3)) % 4; cx += STEP[cd][0]; cy += STEP[cd][1]; i += 1
        k = max(range(len(B.word)), key=lambda k: match(word, B.word, k)); e = match(word, B.word, k)
        res.append((word[i:len(word) - e], cx + n * B.h, cy - n * A.h, e, k)); 
        if e < 4 * len(B.word): print("lap", n, "does not end on wall B; laps before:", [len(r[0]) for r in res]); return
    print("turns between the clean walls:", [len(r[0]) for r in res])
    for m in range(1, 13):
        if all(words[i] == words[i - m] for i in range(max(m, laps - 3 * m - 4), laps)) and laps > 3 * m + 4:
            print(f"PERIOD {m}: turns while the ant is less than {R} squares from the corner:", " | ".join(words[-m:]), "\nfull period without joints on the walls:", all(res[i][:3] == res[i - m][:3] for i in range(laps - 2 * m, laps))); return
    print("no period up to 12")


def match(word, w, k):
    n = 0
    while n < len(word) and word[-1 - n] == w[(k - n) % len(w)]: n += 1
    return n


main()
