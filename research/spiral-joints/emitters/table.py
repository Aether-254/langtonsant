"""Table of the SUMMARY lines of emit.rs for the README.   python3 table.py LOG..."""
import sys, re, ast
print("| log | trials | same again | regular, other pieces | gap shrank, then regular | lost | of these followed | highway | UNUSUAL or unresolved | laps before regular / lost, below |\n|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
for f in sys.argv[1:]:
    s = next(l for l in open(f) if l.startswith("SUMMARY")); d = ast.literal_eval(s[s.index("{"):].strip()); g = d.get; h = [ast.literal_eval(z) for z in re.findall(r"=(\[[\d, ]+\])", s)]
    top = lambda b: max((8 * i + 8 for i, n in enumerate(b) if n), default=0)
    reg = sum(g("regular:" + k, 0) for k in ("more pieces", "fewer pieces", "other words"))
    print(f"| {f.split('/')[-1]} | {int(re.search(r'trials=(\d+)', s).group(1)):,} | {g('same',0):,} | {reg:,} | {g('shrinking gap, regular afterwards',0)} of {g('laps with a shrinking gap',0)} | {g('lost',0)+g('lost late',0)+g('lost:followed',0):,} | {g('lost:followed',0):,} | {g('lost:followed:highway',0):,} | {g('UNUSUAL:200 laps, not regular',0)+g('lost:followed:UNRESOLVED',0)+g('edge',0)} | {top(h[-2])} / {top(h[-1])} |")
