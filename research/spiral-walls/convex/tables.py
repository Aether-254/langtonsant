"""Tables for README.md from results/deviations.txt and results/words.txt.   python3 tables.py"""
import re
rows = {}; last = None; stopped = set()
for l in open("results/deviations.txt"):
    if l.startswith("TIME"): last = "stopped"; continue
    if not l.startswith("SUMMARY"): continue
    a, b = l.split()[1:3]; o = dict(re.findall(r"(\w+)=([\d,-]+)", l.split("|")[0])); h = eval(l[l.index("survived [") + 9:])
    key = (a, b, int(o["budget"]), o["depth"].split(",")[0], o.get("cut", "0"), o.get("extra", "600"))
    rows[key] = (sum(h), h, last is None, int(re.search("lap-too-long=([0-9]+)", l)[1])); last = None
print("| A to B | flips | depth | cut | fillings run | at least 3 laps | at least 6 | longest lap allowed | most laps | laps given up as too long | finished |\n|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|")
for (a, b, k, d, c, e), (n, h, done, hit) in sorted(rows.items(), key=lambda r: (r[0][0] != r[0][1], r[0])):
    if a == b or k > 3: print(f"| `{a}` to `{b}` | {k} | {d} | {c} | {n:,} | {sum(h[3:]):,} | {sum(h[6:]):,} | +{e} | {len(h) - 1} | {hit:,} | {'yes' if done else 'no'} |")
mixed = [r for r in rows.items() if r[0][0] != r[0][1] and r[0][2] == 3]
print(f"\nmixed pairs, 3 flips: {len(mixed)} runs, {len({r[0][:2] for r in mixed})} pairs, {sum(r[1][0] for r in mixed):,} fillings, not finished: {[r[0] for r in mixed if not r[1][2]]}")
best = {}
for r in mixed: best[r[0][:2]] = max(best.get(r[0][:2], 0), len(r[1][1]) - 1)
print("most laps:", ", ".join(f"{a} to {b} {n}" for (a, b), n in sorted(best.items(), key=lambda z: -z[1])))
import os
if os.path.exists("results/words.txt"):
    print("\n@@\n| A to B | kind | N | m | words tried (nodes) | corners |\n|---|---|---:|---:|---:|---:|")
    for l in open("results/words.txt"):
        z = l.replace(",", "").replace(":", "").split()
        if z[0] == "SUMMARY": print(f"| `{z[1]}` to `{z[2]}` | {z[3]} | {z[6]} | {z[10]} | {int(z[11]):,} | {z[15]} |")
        if z[0] == "STOPPED": print(f"| `{z[1]}` to `{z[2]}` | {z[3]} | {z[4]} | {z[5]} | not finished | - |")
