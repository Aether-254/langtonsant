#!/usr/bin/env python3
"""Generate passive pieces and the independent kernel reductions.

A card stores a mask and the least known number of entrances into
columns two and three earned by this piece. These fees are checked
at every west return by the Lean machine, not assumed from this file.
"""
from pathlib import Path
import sys

SHARDS = 67

def mask(b):
    return sum(1 << (16*(10+y)+x) for x,y in b)

def normalize(b):
    d = max(y for x,y in b)//2*2-8
    assert all(0 <= x < 16 and -10 <= y-d < 10 for x,y in b)
    return frozenset((x,y-d) for x,y in b)

def search(pool, bound):
    q = [(frozenset(), frozenset(), 1, 0, 0, 1, 0, 0)]
    cards = {}
    while q:
        b, u, c, x, y, d, t, v = q.pop()
        while x >= 0 and 2*c+v < 40:
            assert t < 320 and x < 11 and -24 <= y <= 24
            if (x,y) not in b and (x,y) not in u:
                for k in range(1,bound-c+1):
                    for g,w in pool[k].items():
                        for gx,gy in g:
                            if x != gx or (y-gy)%2:
                                continue
                            a = frozenset((xx,yy+y-gy) for xx,yy in g)
                            if b.isdisjoint(a) and u.isdisjoint(a):
                                q.append((a|b,u,c+k,x,y,d,t,v+w))
            u = u|{(x,y)}
            d = (d+(-1 if (x,y) in b else 1))%4
            b = b^{(x,y)}
            x += (d==1)-(d==3)
            y += (d==0)-(d==2)
            v += (x in (2,3) and d==1)
            t += 1
        if x < 0 and c == bound:
            g = normalize(b)
            cards[g] = min(v,cards.get(g,v))
    return cards

def encode(pool):
    assert all(0 <= w < 32 for w in pool.values())
    return sorted(mask(g)*32+w for g,w in pool.items())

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
    for k in range(1,9):
        pool[k] = search(pool,k)
    assert [len(p) for p in pool.values()] == [1,1,2,6,22,90,310,1115]
    with Path("NinePool.lean").open("w",encoding="utf8") as out:
        print("namespace LangtonsAnt.FreshPieces.Nine\n",file=out)
        print("def plain : Nat → List Nat",file=out)
        for k in range(1,5):
            print(f"  | {k} => ["+",\n          ".join(map(hex,encode(pool[k])))+"]", file=out)
        print("  | _ => []\n",file=out)
        for k in range(5,9):
            bins = [[] for _ in range(SHARDS)]
            for code in encode(pool[k]):
                bins[(code//32)%SHARDS].append(code)
            print(f"def table{k} (r : Nat) : List Nat :=\n  "+tree(bins,0,SHARDS,"  ")+"\n",file=out)
        print("end LangtonsAnt.FreshPieces.Nine",file=out)

def emit_checks():
    for row in range((SHARDS+3)//4):
        with Path(f"NineChecks{row}.lean").open("w",encoding="utf8") as out:
            print("import NineMachine\n",file=out)
            print("namespace LangtonsAnt.FreshPieces.Nine\n",file=out)
            print("set_option maxRecDepth 20000",file=out)
            print("set_option maxHeartbeats 25000000\n",file=out)
            for i in range(4*row,min(4*row+4,SHARDS)):
                print(f"theorem checked_{i} : check {i} 320 1 0 0 0 (0,0) .east = true := by decide +kernel",file=out)
            print("\nend LangtonsAnt.FreshPieces.Nine",file=out)

if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("Run in a fresh check directory with no arguments.")
    emit_pool()
    emit_checks()

