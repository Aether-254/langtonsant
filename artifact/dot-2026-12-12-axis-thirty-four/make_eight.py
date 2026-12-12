#!/usr/bin/env python3
"""Regenerate just the candidate passive pools; Lean verifies closure."""
from collections import Counter

def encode(b, bias):
    return sum(1 << (16*(bias+y)+x) for x,y in b)

def normalize(b):
    d = max(y for x,y in b)//2*2-8
    assert all(0<=x<16 and -10<=y-d<10 for x,y in b)
    return frozenset((x,y-d) for x,y in b)

def search(pool, bound):
    q = [(frozenset(),frozenset(),1,0,0,1,0,0,None)]
    masks = set()
    # A potential eighth pass is available for profiling but is not
    # needed for the exported pool.
    weights = Counter()
    while q:
        b,u,c,x,y,d,t,r,key = q.pop()
        while x>=0 and c+r<18:
            assert t<600 and x<13 and -24<=y<=24
            weights[key] += 1
            if (x,y) not in b and (x,y) not in u:
                for k in range(1,bound-c+1):
                    for g in pool[k]:
                        for gx,gy in g:
                            if x!=gx or (y-gy)%2:
                                continue
                            a = frozenset((xx,yy+y-gy) for xx,yy in g)
                            if b.isdisjoint(a) and u.isdisjoint(a):
                                nk = (encode(b,64),encode(g,10)) if c<5<=c+k else key
                                q.append((a|b,u,c+k,x,y,d,t,r,nk))
            u = u|{(x,y)}
            d = (d+(-1 if (x,y) in b else 1))%4
            b = b^{(x,y)}
            x += (d==1)-(d==3)
            y += (d==0)-(d==2)
            r += (x==9 and d==1)
            t += 1
        if x<0 and c==bound and c<8:
            masks.add(normalize(b))
    return masks,weights

def generate():
    pool = {}
    for k in range(1,8):
        pool[k],_ = search(pool,k)
    return pool

def write(pool):
    print("def library : Pool")
    for k,masks in pool.items():
        print("  |",k,"=> [")
        print(",\n".join("      "+hex(g) for g in sorted(encode(b,10) for b in masks))+"]")
    print("  | _ => []")

def certs():
    import pathlib
    for row in range(8):
        path = pathlib.Path(f"EightChecks{row}.lean")
        with path.open("w",encoding="utf8") as f:
            print("import EightMachine\n",file=f)
            print("namespace LangtonsAnt.FreshPieces.Eight\n",file=f)
            print("set_option maxRecDepth 20000",file=f)
            print("set_option maxHeartbeats 25000000\n",file=f)
            for i in range(4*row,min(4*row+4,31)):
                print(f"theorem checked_{i} : check {i} 600 1 0 0 0 (0,0) .east = true := by decide +kernel",file=f)
            print("\nend LangtonsAnt.FreshPieces.Eight",file=f)

if __name__ == "__main__":
    import sys
    if sys.argv[1:] == ["checks"]:
        certs()
    else:
        write(generate())
