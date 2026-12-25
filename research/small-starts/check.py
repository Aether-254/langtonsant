"""check.py boards.txt [count]: re-check boards (one JSON list of squares per line, last field) in two independent ways.
1. own set-of-cells simulation: 104-periodic turns at the end? walls? 2. tools/fold.py of nasqret/langton (finite proof check)."""
import json, sys, os
sys.path.insert(0, os.environ.get("LANGTON", "/home/user/nasqret/langton") + "/tools")
import fold
def walk(black, n):
    b, x, y, h, w = set(map(tuple, black)), 0, 0, 0, bytearray()
    seen = set()
    for _ in range(n):
        p = (x, y); seen.add(p)
        if p in b: b.remove(p); h = (h + 3) % 4; w.append(1)
        else: b.add(p); h = (h + 1) % 4; w.append(0)
        x += (0, 1, 0, -1)[h]; y += (1, 0, -1, 0)[h]
    return b, w, seen
done = json.load(open(os.environ.get("LANGTON", "/home/user/nasqret/langton") + "/data/twelve.json"))["starts"]
known = {json.dumps(sorted(s["black"])) for s in done}
ok = 0
for line in open(sys.argv[1]):
    b = sorted(json.loads(line.split()[-1]))
    _, w, seen = walk(b, 60000)
    periodic = w[-2080:] == w[-2184:-104]
    unread = [c for c in b if tuple(c) not in seen]
    try:
        cert, facts = fold.search(dict(black=b, ant=[0, 0], heading=0))
        v = "PASS lap_growth %s settles %s" % (facts.get("lap_growth"), fold.settles(dict(black=b, ant=[0, 0], heading=0), cert)); ok += 1
    except Exception as e:
        v = type(e).__name__ + " " + str(e)[:80]
    print(len(b), "known" if json.dumps(b) in known else "NEW", "fold:", v, "| own run: periodic", periodic, "unread", len(unread), json.dumps(b).replace(" ", ""), flush=True)
print("passed", ok)
