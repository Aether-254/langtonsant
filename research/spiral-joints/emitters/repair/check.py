"""Second check of the corners that repair.rs reports; shares no code with it.   python check.py LOG...
Draws the path of 40 laps along two long walls, with the corner words in turn at the reported places, and demands that the colours fit:
a square visited before has the colour that this visit left, and from lap 20 on a square never visited before is white.
Then the words are taken apart (V = wall word, Q = 30-turn piece of ../../corners/README.md) to count the different kinds:
two corners are of one kind if their words agree after every run of V and every run of Q is shortened to one copy."""
import re, sys
V = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"; Q = "LRRLRRRRLLLLRLRRRRLRRRRLLLLRLR"; STEP = [(0, 1), (1, 0), (0, -1), (-1, 0)]
def fits(words, off, convex, laps=40):
    col = {}; n = len(words); far = 10 * laps + 120
    for m in range(laps):
        c = -2 * m if convex else 2 * m; x, y, h = far // 4 * 4 - 6 * m, 2 * m, 0; a = x - c - off[m % n]
        if a % 4: return "the start does not fit"
        text = V * (a // 4) + words[m % n]; k = 0
        while True:
            if k == len(text): text += V
            if k % 32 == len(words[m % n]) % 32 and k >= a * 8 + len(words[m % n]) and (-y if convex else y) >= far - 8 * m: break
            t = text[k]; old = col.get((x, y))
            if old is None and t == "L" and m >= 20 and k >= 64 or old is not None and old != t: return f"lap {m}, turn {k - 8 * a}"
            col[x, y] = "R" if t == "L" else "L"; h = (h + (1 if t == "R" else 3)) % 4; x += STEP[h][0]; y += STEP[h][1]; k += 1
    return "fits"
def kind(w):
    for p, s in ((V, "v"), (Q, "q")): w = re.sub(f"(?:{p})+", s, w)
    return w.strip("v")
def turns(words):  # the lap at which the words begin does not matter
    n = len(words); return min(tuple(words[(i + j) % n] for j in range(n)) for i in range(n))
def main():
    bad = 0; kinds = {}; seen = set()
    for f in sys.argv[1:]:
        L = open(f).read().split("\n")
        for i, l in enumerate(L):
            if not l.startswith("NEW"): continue
            name, _, off, *words = re.sub(r"\[(.*?)\]", lambda z: z[1].replace(" ", ""), L[i + 1]).split(); off = [int(z) for z in off.split(",")]; vex = l.split()[2] == "convex"
            if l.split()[-1] != "true": print("left out, a joint is still close:", name); continue
            r = fits(words, off, vex); bad += r != "fits"
            if r != "fits": print("NO", name, r)
            kinds.setdefault((vex, turns([kind(w) for w in words])), []).append([len(w) for w in words]); seen.add((vex, turns(words)))
    old = set()
    for l in open("corners.txt"):
        q = l.split(); old.add((q[1] == "convex", turns([kind(w) for w in q[2:]])))
    print(len(seen), "different corners,", bad, "do not fit;", len(kinds), "kinds,", sum(k not in old for k in kinds), "of them not in corners.txt; laps in a period:", sorted({len(k[1]) for k in kinds}))
    for k, v in sorted(kinds.items(), key=lambda z: (z[0][0], min(sum(q) for q in z[1]))):
        print("convex " if k[0] else "concave", "known" if k in old else "NEW  ", len(v), "found, shortest", min(v, key=sum))
if __name__ == "__main__": main()
