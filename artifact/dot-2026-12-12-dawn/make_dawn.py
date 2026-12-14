#!/usr/bin/env python3
"""Generate untrusted candidate masks; closure is checked by the Lean kernel."""
from pathlib import Path
from collections import defaultdict
import sys

SHARDS = 251
GROUP = 1
D, B, P = 16, 52, 134

def poses(a):
    while a:
        t = (a & -a).bit_length()-1
        yield t%D, t//D-B
        a &= a-1

def place(a,d):
    return a<<(D*d) if d>=0 else a>>(-D*d)

def normalize(a):
    shift = ((a.bit_length()-1)//D-B)//2*2
    g = place(a,-shift)
    assert place(g,shift) == a
    assert all(0<=x<16 and -18<=y<2 for x,y in poses(g))
    return g

def search(pool,k):
    contacts = defaultdict(list)
    for cost,gs in pool.items():
        for g,(q,v,w) in gs.items():
            for x,y in poses(g):
                contacts[cost,x,y%2].append((g,y,q,v,w))
    cards = {}
    jobs = [(0,0,0,0,1,1,0,0,0,0)]
    while jobs:
        b,u,x,y,d,c,t,q,v,w = jobs.pop()
        while 0<=x and t<P:
            if q>13 or 2*c+v>34 or c+q+v>35 or w>10:
                break
            assert x<13 and -24<=y<=24
            j = D*(B+y)+x
            cell = 1<<j
            if c<k and not (b|u)&cell:
                for z in range(1,k-c+1):
                    for g,gy,q2,v2,w2 in contacts[z,x,y%2]:
                        a = place(g,y-gy)
                        if not a&(b|u):
                            jobs.append((a|b,u,x,y,d,c+z,t,q+q2,v+v2,w+w2))
            u |= cell
            d = (d+(-1 if b&cell else 1))%4
            b ^= cell
            x += (d==1)-(d==3)
            y += (d==0)-(d==2)
            q += (d==1 and x==1)
            v += (d==1 and x==2)
            w += (d==1 and x==3)
            t += 1
        if x<0 and c==k and t<P:
            if q>12 or 2*c+v>31 or c+q+v>32 or w>9:
                continue
            code = normalize(b)
            r,s,u = cards.get(code,(99,99,99))
            cards[code] = min(r,q),min(s,v),min(u,w)
    return cards

def encode(pool):
    return sorted((g>>(D*(B-18)))*32768+1024*w+32*v+q for g,(q,v,w) in pool.items())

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
    for k in range(1,11):
        pool[k] = search(pool,k)
    assert [len(p) for p in pool.values()] == [1,1,2,6,21,76,235,750,2085,5141]
    with Path("DawnPool.lean").open("w",encoding="utf8") as out:
        print("namespace LangtonsAnt.FreshPieces.Dawn\n",file=out)
        print("def plain : Nat → List Nat",file=out)
        for k in range(1,6):
            print(f"  | {k} => ["+",\n          ".join(map(hex,encode(pool[k])))+"]", file=out)
        print("  | _ => []\n",file=out)
        for k in range(1,11):
            bins = [[] for _ in range(SHARDS)]
            for code in encode(pool[k]):
                bins[(code//32768)%SHARDS].append(code)
            print(f"def table{k} (r : Nat) : List Nat :=",file=out)
            if k<=5:
                for j,b in enumerate(bins):
                    if b: print(f"  if r={j} then ["+",".join(map(hex,b))+"] else",file=out)
                print("  []\n",file=out)
            else:
                print("  "+tree(bins,0,SHARDS,"  ")+"\n",file=out)
        print("end LangtonsAnt.FreshPieces.Dawn",file=out)

def merge(a,b):
    if b == a+1:
        return f"(unit checked_{a})"
    m = (a+b)//2
    return f"(join {merge(a,m)} {merge(m,b)})"

def emit_checks():
    groups = (SHARDS+GROUP-1)//GROUP
    for row in range(groups):
        with Path(f"DawnChecks{row}.lean").open("w",encoding="utf8") as out:
            print("import DawnMachine\n",file=out)
            print("namespace LangtonsAnt.FreshPieces.Dawn\n",file=out)
            print("set_option maxRecDepth 20000",file=out)
            print("set_option maxHeartbeats 25000000\n",file=out)
            for i in range(GROUP*row,min(GROUP*(row+1),SHARDS)):
                print(f"theorem checked_{i} : check {i} 134 1 0 0 0 0 0 0 (0,0) .east = true := by decide +kernel",file=out)
            print("\nend LangtonsAnt.FreshPieces.Dawn",file=out)
    with Path("DawnCertificate.lean").open("w",encoding="utf8") as out:
        for row in range(groups):
            print(f"import DawnChecks{row}",file=out)
        print("\nnamespace LangtonsAnt.FreshPieces.Dawn\n",file=out)
        print("set_option maxHeartbeats 1000000\n",file=out)
        print(f"theorem checked : Passes 134 1 0 0 0 0 0 0 (0,0) .east := by",file=out)
        print("  rw [Passes,ite_eq_left (by decide : 1<6)]",file=out)
        print(f"  have h : Block 0 {SHARDS} := "+merge(0,SHARDS),file=out)
        print("  exact fun i hi => h i (Nat.zero_le i) hi",file=out)
        print("\n#print axioms checked\nend LangtonsAnt.FreshPieces.Dawn",file=out)

if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("Run in a fresh check directory with no arguments.")
    emit_pool()
    emit_checks()
