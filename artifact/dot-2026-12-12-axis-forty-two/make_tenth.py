#!/usr/bin/env python3
"""Generate candidate charged pieces; only the Lean proof establishes closure."""
from pathlib import Path
from collections import defaultdict
import sys

SHARDS = 307
GROUP = 4

def mask(b):
    return sum(1 << (16*(12+y)+x) for x,y in b)

def normalize(b):
    d = max(y for x,y in b)//2*2-8
    assert all(0 <= x < 16 and -12 <= y-d < 10 for x,y in b)
    return frozenset((x,y-d) for x,y in b)

def search(pool, bound):
    by_contact = defaultdict(list)
    for k,cards in pool.items():
        for g,(a,b) in cards.items():
            for x,y in g:
                by_contact[k,x,y%2].append((g,a,b,y))
    q = [(frozenset(), frozenset(), 1, 0, 0, 1, 0, 0, 0)]
    cards = {}
    while q:
        b, u, c, x, y, d, t, v, w = q.pop()
        while x >= 0 and c + min(2,max(0,v-12)) + (w>=12) + min(3,max(0,w-14)) < 11:
            assert t < 350 and x < 13 and -24 <= y <= 24
            if (x,y) not in b and (x,y) not in u:
                for k in range(1,bound-c+1):
                    for g,v2,w2,gy in by_contact[k,x,y%2]:
                        a = frozenset((xx,yy+y-gy) for xx,yy in g)
                        if b.isdisjoint(a) and u.isdisjoint(a):
                            q.append((a|b,u,c+k,x,y,d,t,v+v2,w+w2))
            u = u|{(x,y)}
            d = (d+(-1 if (x,y) in b else 1))%4
            b = b^{(x,y)}
            x += (d==1)-(d==3)
            y += (d==0)-(d==2)
            v += (x==2 and d==1)
            w += (x==5 and d==1)
            t += 1
        if x < 0 and c == bound:
            g = normalize(b)
            a2,a5 = cards.get(g,(14,17))
            cards[g] = min(v,a2),min(w,a5)
    return cards

def encode(pool):
    return sorted(mask(g)*1024+32*w+v for g,(v,w) in pool.items())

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
    for k in range(1,10):
        pool[k] = search(pool,k)
    assert [len(p) for p in pool.values()] == [1,1,2,6,22,94,387,1572,4327]
    with Path("AxisTenPool.lean").open("w",encoding="utf8") as out:
        print("namespace LangtonsAnt.FreshPieces.Tenth\n",file=out)
        print("def plain : Nat → List Nat",file=out)
        for k in range(1,5):
            print(f"  | {k} => ["+",\n          ".join(map(hex,encode(pool[k])))+"]", file=out)
        print("  | _ => []\n",file=out)
        for k in range(1,10):
            bins = [[] for _ in range(SHARDS)]
            for code in encode(pool[k]):
                bins[(code//1024)%SHARDS].append(code)
            print(f"def table{k} (r : Nat) : List Nat :=",file=out)
            if k<=4:
                for j,b in enumerate(bins):
                    if b: print(f"  if r={j} then ["+",".join(map(hex,b))+"] else",file=out)
                print("  []\n",file=out)
            else:
                print("  "+tree(bins,0,SHARDS,"  ")+"\n",file=out)
        print("end LangtonsAnt.FreshPieces.Tenth",file=out)

def merge(a,b):
    if b == a+1:
        return f"(unit checked_{a})"
    m = (a+b)//2
    return f"(join {merge(a,m)} {merge(m,b)})"

def emit_checks():
    groups = (SHARDS+GROUP-1)//GROUP
    for row in range(groups):
        with Path(f"AxisTenChecks{row}.lean").open("w",encoding="utf8") as out:
            print("import AxisTenMachine\n",file=out)
            print("namespace LangtonsAnt.FreshPieces.Tenth\n",file=out)
            print("set_option maxRecDepth 20000",file=out)
            print("set_option maxHeartbeats 25000000\n",file=out)
            for i in range(GROUP*row,min(GROUP*(row+1),SHARDS)):
                print(f"theorem checked_{i} : check {i} 350 1 0 0 0 0 (0,0) .east = true := by decide +kernel",file=out)
            print("\nend LangtonsAnt.FreshPieces.Tenth",file=out)
    with Path("AxisTenCertificate.lean").open("w",encoding="utf8") as out:
        for row in range(groups):
            print(f"import AxisTenChecks{row}",file=out)
        print("\nnamespace LangtonsAnt.FreshPieces.Tenth\n",file=out)
        print("set_option maxHeartbeats 1000000\n",file=out)
        print(f"theorem checked : Passes 350 1 0 0 0 0 (0,0) .east := by",file=out)
        print("  rw [Passes,ite_eq_left (by decide : 1<6)]",file=out)
        print(f"  have h : Block 0 {SHARDS} := "+merge(0,SHARDS),file=out)
        print("  exact fun i hi => h i (Nat.zero_le i) hi",file=out)
        print("\n#print axioms checked\nend LangtonsAnt.FreshPieces.Tenth",file=out)

if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("Run in a fresh check directory with no arguments.")
    emit_pool()
    emit_checks()
