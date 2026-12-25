"""corners.txt from the logs of grow.rs: for every pair of walls the corners with the shortest words, and their squares."""
import glob, re
print("# A B kind m offA offB squares-flipped   (core words of the m laps in the comment above each line)")
for f in sorted(glob.glob("results/conv*.txt") + glob.glob("results/conc*.txt")):
    kind, a, b = re.match(r"results/([a-z]+)_([^_]+)_([^_.]+)", f).groups(); L = open(f).read().split("\n"); out = []
    for i, l in enumerate(L):
        m = re.match(r"CORNER m=(\d+) steps=\[(.*?)\] trial=\d+ off=(\d+),(\d+) junk=(.*)", l)
        if m: out.append((sum(map(int, m[2].split(","))), int(m[1]), m[3], m[4], m[5], L[i + 1].strip()))
    for n, m, oa, ob, j, w in sorted(out)[:3 if kind == "concave" else 9]:
        print(f"# {w or '(empty: wall A runs straight into wall B)'}\n{a} {b} {kind} {m} {oa} {ob} \"{j}\"")
