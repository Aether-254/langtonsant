#!/usr/bin/env python3
"""Untrusted table finder for the seventh-entry transfer."""
from collections import Counter

def lower(b, shift):
    return sum(1 << (8*(10+y-shift)+x) for x,y in b)

def offset(b):
    lo = min(y for x,y in b)
    hi = max(y for x,y in b)
    if lo < -14:
        return -6
    if lo < -12:
        return -4
    if lo < -10:
        return -2
    if hi >= 12:
        return 4
    if hi >= 10:
        return 2
    return 0

def active(b):
    return sum(1 << (8*(32+y)+x) for x,y in b)

def stage(prev,cap):
    pending = [(frozenset(),1,0,0,1,0,None)]
    results, targets, stats = set(), set(), Counter()
    while pending:
        b,c,x,y,d,t,tid = pending.pop()
        while 0 <= x < 8:
            assert t < 300 and y >= -32
            stats[tid] += 1
            if c < 7 and (x,y) not in b:
                assert c <= 6 and -12 <= y <= 12
                for k in range(1,cap-c+1):
                    for g in prev[k]:
                        for gx,gy in g:
                            if x != gx or (y-gy)%2:
                                continue
                            a = frozenset((u,v+y-gy) for u,v in g)
                            if b.isdisjoint(a):
                                m = active(b|a) if c<5<=c+k else tid
                                pending.append((b|a,c+k,x,y,d,t,m))
            d = (d+(-1 if (x,y) in b else 1))%4
            b = b^{(x,y)}
            y += (d==0)-(d==2)
            x += (d==1)-(d==3)
            t += 1
        if x==8:
            assert c == 7 and d == 1
            targets.add((active(b),y))
        elif c == cap and c < 7:
            dz = offset(b)
            assert all(-10 <= v-dz <= 9 for u,v in b)
            results.add(frozenset((u,v-dz) for u,v in b))
    return results, targets, stats

def search():
    prev = {}
    for k in range(1,7):
        prev[k],_,_ = stage(prev,k)
    _,tickets,st = stage(prev,7)
    return sorted(lower(b,0) for b in prev[6]),sorted(tickets),st

def tables():
    six,terms,_ = search()
    print("def six : List Nat := [")
    print(",\n".join("  "+hex(v) for v in six)+"]")
    print()
    print("def tickets : List (Nat × Int) := [")
    print(",\n".join(f"  ({hex(v)}, {y})" for v,y in terms)+"]")

if __name__ == "__main__":
    tables()
