"""Which corner could replace a corner that has absorbed a single joint? Compare displacements modulo 4."""
import os, re
from local import corners, walk, V
two = [w for w in re.findall(r"[RL]{100,}", open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'mutate_staircase_3044.txt')).read()) if len(w) in (141, 221)]
c = corners(8, 4)
for w in set(two):
    c["two-lap %d" % len(w)] = w
r = {}
for n, w in c.items():
    dx, dy, h = walk(w, 0, 0, 0)[1:]
    r.setdefault((dx + dy) % 4 if h == 1 else "other frame", []).append(n)
print({k: (len(v), v[:3], v[-3:]) for k, v in r.items()})
print("needed after absorbing one joint with nothing passed on:", (1 - 6) % 4)
