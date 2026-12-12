import re,sys,os,glob
mods = {
 'A310':'scratch-codex/persist-a-width/A310CutFreeEightTwelveRepair.lean',
 'A311':'scratch-codex/persist-a-width/A311CutFreeEightDeficitStructure.lean',
 'BP151':'scratch-codex/persist-bprime/BP151VoltageSignCountExact.lean',
 'CaseI103':'scratch-codex/persist-d/CaseI103Family19Band0PerClause.lean',
 'CaseI104':'scratch-codex/persist-d/CaseI104Family17AssemblyObligation.lean',
 'Round148':'scratch-codex/persist-c/Round148RankUsedCrossWordThresholds.lean',
 'A312':'scratch-codex/persist-a-width/A312CutFreeEightDeficitIdentity.lean',
}
for k,p in mods.items():
    src=open(p).read()
    defs=set(re.findall(r'^\s*(?:private\s+)?def\s+([A-Za-z0-9_\u2080-\u209c]+)',src,re.M))
    thms=set(re.findall(r'^\s*(?:private\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_\u2080-\u209c]+)',src,re.M))
    prints=set(re.findall(r'#print axioms\s+(?:LangtonsAnt\.)?[A-Za-z0-9_.]*?([A-Za-z0-9_]+)\s*$',src,re.M))
    d=sorted(prints & defs); t=sorted(prints & thms); u=sorted(prints - defs - thms)
    print(f"{k:9s} prints={len(prints):3d} theorem-rows={len(t):3d} def-Props-printed={len(d):2d} unresolved={len(u)}")
    if d: print("    DEF-ROWS:", ", ".join(d))
    if u: print("    UNMATCHED:", ", ".join(u))

# Usage: edit `mods` or import and call. Rule (round 38): a row printed by
# `#print axioms <name>` where <name> is a `def` is NOT a theorem row. A
# `def : Prop` prints "does not depend on any axioms", so a naive
# zero-axiom count silently counts unproved obligations as axiom-free theorems.
# Measured 2026-12-10 round 38: Round148 = 26 prints = 23 theorem rows + 3 def
# rows (2 of them bare/refuted `def : Prop`) => 16 zero-axiom THEOREMS, not 18.
