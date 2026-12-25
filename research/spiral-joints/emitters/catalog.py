"""List of all corner words in logs of emit.rs that are new.   python3 catalog.py LOG... > results/corners.txt
Known ones (KNOWN lines, ../corners/multi_lap/corners_found.txt, 303, 333, 363, 393, 423) are marked. Repeats of the same word in
another base are dropped. class = dx + dy mod 4 of the ant's displacement when it arrives going west; it is the same in all laps."""
import sys, os, re
from check import V, along
from words import cut
here = os.path.dirname(os.path.abspath(__file__)); known = set(open(os.path.join(here, "../corners/multi_lap/corners_found.txt")).read().split())
seen = set(); rows = []; bad = 0
for f in sys.argv[1:]:
    L = open(f).read().split("\n")
    for l, w in zip(L, L[1:]):
        if not l.startswith("NEW corner"): continue
        ws = w.strip().split("|"); key = min(tuple(ws[i:] + ws[:i]) for i in range(len(ws)))
        if key in seen: continue
        seen.add(key); d = [along(z) for z in ws]; cl = {sum(q) % 4 for q in d}; bad += len(cl) > 1
        t = (ws[0].count("R") - ws[0].count("L")) % 4; m = re.search(r"regular m=(\d+)", l).group(1)
        rows.append((t, len(ws[0]) + len(ws[-1]), f"{'concave' if t == 1 else 'convex'} {'/'.join(str(len(z)) for z in ws)} period {len(ws)} displacement {d} class {sorted(cl)} {'KNOWN' if all(z in known for z in ws) else 'new'} parts: {' || '.join(cut(z) for z in ws)}\n  " + "\n  ".join(ws)))
rows.sort(key=lambda r: r[:2])
print(f"# {len(rows)} corners; class not constant in {bad}")
for r in rows: print(r[2])
