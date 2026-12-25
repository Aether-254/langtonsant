"""Tables of README.md from the logs in results/."""
import glob, re
def forward():
    T = {}
    for f in sorted(glob.glob("results/convex_*.txt")):
        l = [z for z in open(f) if z.startswith("SUMMARY")]
        if not l: continue
        m = re.match(r"SUMMARY (\w+) (\w+) convex trials=(\d+) after0/1/2/3laps=\[(.*?)\] longer=\[(.*?)\].*corners=(\d+) unresolved=(\d+)", l[0])
        a = list(map(int, m[4].split(","))); h = list(map(int, m[5].split(","))); t = T.setdefault((m[1], m[2]), [0, 0, 0, 0, 0])
        k = 3 + max([i for i, x in enumerate(h[:-1]) if x], default=-3); t[0] += int(m[3]); t[1] += a[3]; t[2] = max(t[2], k); t[3] += h[-1]; t[4] += int(m[7])
    print("| A to B | trials | at least 3 laps | longest failed run, laps | 48 laps |\n|---|---:|---:|---:|---:|")
    for (a, b), t in sorted(T.items(), key=lambda z: (z[0] == ("V", "V"), z[0][0] != z[0][1], z[0])): print(f"| `{a}` to `{b}` | {t[0]:,} | {t[1]:,} | {t[2]} | {t[3]} |")
def backward():
    T = {}
    for f in ("results/back.txt", "results/back_small.txt"):
        for l in open(f):
            m = re.match(r"(\w+) (\w+) (\w+) back=(\d+) height=(\d+) .* (EXHAUSTED|CAP) .*=(\d+)$", l)
            if m: T.setdefault((m[3], m[1], m[2]), {})[int(m[4]), int(m[5])] = (m[6], int(m[7]))
    print("| corner | exhausted windows (B, H) | corner found | state cap reached, nothing found so far |\n|---|---|---|---|")
    for (k, a, b), w in sorted(T.items(), key=lambda z: (z[0][0] == "concave", z[0][1:])):
        ex = sorted(z for z in w if w[z][0] == "EXHAUSTED"); ex = [z for z in ex if not any(y != z and y[0] >= z[0] and y[1] >= z[1] for y in ex)]
        print(f"| {k}, `{a}` to `{b}` | {', '.join(map(str, ex))} | {'yes' if any(v[1] for v in w.values()) else 'none'} | {', '.join(str(z) for z in sorted(w) if w[z] == ('CAP', 0)) or '-'} |")
if __name__ == "__main__": forward(); print(); backward()
