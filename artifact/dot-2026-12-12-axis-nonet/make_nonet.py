#!/usr/bin/env python3
"""Generate return cards and shard modules for the nine-entry capture test.
Every generated choice is checked by Lean. No Python result is trusted.
"""

from pathlib import Path
from collections import defaultdict
import sys

SHARDS = 157
BUDGET = 9
REACH = 27
FUEL = 2300
GROUP = 2

def mask(b):
    return sum(1 << (32*(16+y)+x) for x,y in b)

canon=0x300780b41bc2a865a
def captured(b,x,y,d):
    if d==1 and x>=8:
        if not ((x,y-1) in b and (x,y+1) in b and (x,y+2) in b and (x,y+4) in b): return False
        test=canon
        for a,h in b:
            if a>=x and -2 <= a+h-x-y <=8:
                if a>x+5: return False
                test ^= 1 << (11*(a-x)+a+h-x-y+2)
        return not test
    if d==0 and x>=11:
        if not ((x+1,y) in b and (x-1,y) in b and (x-2,y) in b and (x-4,y) in b): return False
        test=canon
        for a,h in b:
            if h>=y and -2 <= h-a-y+x <=8:
                if h>y+5:return False
                test ^= 1 << (11*(h-y)+h-a-y+x+2)
        return not test
    return False

def normalize(b):
    d = max(y for x,y in b)//2*2-16
    assert all(0 <= x < 32 and -16 <= y-d < 18 for x,y in b)
    return frozenset((x,y-d) for x,y in b)

def search(pool, bound):
    by_contact = defaultdict(list)
    for k,cards in pool.items():
        for g in cards:
            for x,y in g:
                by_contact[k,x,y%2].append((g,y))
    q = [(frozenset(), frozenset(), 1, 0, 0, 1, 0)]
    cards = set()
    while q:
        b, u, c, x, y, d, t = q.pop()
        while x >= 0:
            assert t < FUEL and x < REACH and -40 <= y+16 <= 48
            assert c == BUDGET or -7 <= y+16
            if c >= 7 and captured(b,x,y,d):
                break
            if (x,y) not in b and (x,y) not in u:
                for k in range(1,bound-c+1):
                    for g,gy in by_contact[k,x,y%2]:
                        a = frozenset((xx,yy+y-gy) for xx,yy in g)
                        if b.isdisjoint(a) and u.isdisjoint(a):
                            q.append((a|b,u,c+k,x,y,d,t))
            if c < bound: u = u|{(x,y)}
            d = (d+(-1 if (x,y) in b else 1))%4
            b = b^{(x,y)}
            x += (d==1)-(d==3)
            y += (d==0)-(d==2)
            t += 1
        if x < 0 and c == bound and bound < BUDGET:
            cards.add(normalize(b))
    return cards

def encode(pool):
    return sorted(mask(g) for g in pool)

def tree(bins, i, j, pad):
    if j == i+1:
        if not bins[i]:
            return "[]"
        return "["+(",\n"+pad+" ").join(map(hex,bins[i]))+"]"
    k = (i+j)//2
    a = tree(bins,i,k,pad+"  ")
    b = tree(bins,k,j,pad+"  ")
    if a == b:
        return a
    return f"if r < {k} then\n{pad}  {a}\n{pad}else\n{pad}  {b}"

def emit_pool():
    pool = {}
    for k in range(1,BUDGET):
        pool[k] = search(pool,k)
    assert [len(p) for p in pool.values()] == [1,1,2,6,22,94,390,1725]
    with Path("NonetPool.lean").open("w",encoding="utf8") as out:
        print("import ClusterMachine\n",file=out)
        print("namespace LangtonsAnt.FreshPieces.Nonet\nopen Cluster\n",file=out)
        print("def plain : Nat → List Nat",file=out)
        for k in range(1,6):
            print(f"  | {k} => ["+",\n          ".join(map(hex,encode(pool[k])))+"]", file=out)
        print("  | _ => []\n",file=out)
        for k in range(1,BUDGET):
            bins = [[] for _ in range(SHARDS)]
            for code in encode(pool[k]):
                bins[code%SHARDS].append(code)
            print(f"def table{k} (r : Nat) : List Nat :=",file=out)
            if k<=4:
                for j,b in enumerate(bins):
                    if b: print(f"  if r={j} then ["+",".join(map(hex,b))+"] else",file=out)
                print("  []\n",file=out)
            else:
                print("  "+tree(bins,0,SHARDS,"  ")+"\n",file=out)
        print("def bin : Nat → Nat → List Nat",file=out)
        for k in range(1,BUDGET):
            print(f"  | {k} => table{k}",file=out)
        print("  | _ => fun _ => []\n",file=out)
        print(f"def plan : Plan := ⟨{BUDGET},{REACH},{SHARDS},{FUEL},plain,bin⟩",file=out)
        print("\nset_option maxHeartbeats 10000000",file=out)
        print("theorem valid : Valid plan := ⟨by decide,by decide,by decide,by decide +kernel⟩",file=out)
        print("\n#print axioms valid\nend LangtonsAnt.FreshPieces.Nonet",file=out)

def merge(a,b):
    if b == a+1:
        return f"(unit checked_{a})"
    m = (a+b)//2
    return f"(join {merge(a,m)} {merge(m,b)})"

def emit_checks():
    groups = (SHARDS+GROUP-1)//GROUP
    for row in range(groups):
        with Path(f"NonetChecks{row}.lean").open("w",encoding="utf8") as out:
            print("import NonetPool\n",file=out)
            print("namespace LangtonsAnt.FreshPieces.Nonet\nopen Cluster\n",file=out)
            print("set_option maxRecDepth 30000",file=out)
            print("set_option maxHeartbeats 25000000\n",file=out)
            for i in range(GROUP*row,min(GROUP*(row+1),SHARDS)):
                print(f"theorem checked_{i} : check plan {i} plan.fuel 1 0 0 (0,16) .east = true := by decide +kernel",file=out)
            print("\nend LangtonsAnt.FreshPieces.Nonet",file=out)
    with Path("NonetCertificate.lean").open("w",encoding="utf8") as out:
        for row in range(groups):
            print(f"import NonetChecks{row}",file=out)
        print("\nnamespace LangtonsAnt.FreshPieces.Nonet\nopen Cluster\n",file=out)
        print("set_option maxHeartbeats 1500000\n",file=out)
        print("theorem checked : Passes plan plan.fuel 1 0 0 (0,16) .east := by",file=out)
        print("  rw [Passes,ite_eq_left (by decide : 1<5)]",file=out)
        print(f"  have h : Block plan 0 {SHARDS} := "+merge(0,SHARDS),file=out)
        print("  exact fun i hi => h i (Nat.zero_le i) hi",file=out)
        print("\n#print axioms checked\nend LangtonsAnt.FreshPieces.Nonet",file=out)

if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("Run in a fresh check directory with no arguments.")
    emit_pool()
    emit_checks()
