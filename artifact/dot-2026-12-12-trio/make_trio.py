#!/usr/bin/env python3
"""Generate (never trust) a sparse 3-column frontier table with 2-column projections."""
from collections import defaultdict
from pathlib import Path

# Floor, near, high western-episode tables (E2, E4, E6+).
# Copying these constants incorrectly cannot validate an unsound table.
LEGAL = (
    0x8008800880000008800880088000000880088008800000088008800880,
    0x0,
    0x0,
    0x8008900890000000800890089000000080089008900000008008900890000,
    0x8008908900008000908990890000800090899089000080009089908900008000,
    0x8008908900008000908990890000800000000000000000000000800000000000,
    0x89000000000000008900000000000000080000000000000080,
    0x9089908980009089800080000000000090899089800090089089908980009089,
    0x9089908980009089908990898000908990899089800090089089908980009089,
)


def launch(a, b, c, h, label):
    s = 0
    for j in range(1, 5):
        diff = ((a >> j) & 1) - ((b >> (j + 1)) & 1) + ((c >> (j + 2)) & 1)
        s |= (((-diff if j % 2 else diff) & 3) << (2 * (j - 1)))
    return LEGAL[3*label + min(2, h//2 - 1)] >> s & 1

def pair(a, h, d):
    v = d * (2*((a >> h) & 1) - 1)
    j = h + v
    if not 0 <= j <= 14:
        return None
    d = v * (1 - 2*((a >> j) & 1))
    y = j + d
    if not 0 <= y <= 14:
        return None
    return a ^ (1 << h) ^ (1 << j), y, d



def level(h):
    return min(2, h//2)

def expand(a, b, c, lab, wide):
    """The sentinel -1 is the first launch, not a normal exterior lane."""
    if lab < 3:
        for h in range(2, 15, 2):
            if not (h >= 6 if lab < 0 else launch(a,b,c,h,lab)):
                continue
            p = pair(a, h, 1)
            if p is not None:
                u,y,d = p
                yield u,b,c,level(y) if d < 0 else 11+y//2
    elif lab < 11:
        p = pair(a, 2*(lab-3), -1)
        if p is not None:
            u,y,d = p
            yield u,b,c,level(y) if d < 0 else 11+y//2
    elif lab < 27:
        p = pair(b, 2*((lab-11)%8), 1 if lab < 19 else -1)
        if p is not None:
            v,y,d = p
            if d < 0:
                yield a,v,c,3+y//2
            elif wide:
                yield a,v,c,27+y//2
    else:
        assert wide
        p = pair(c, 2*(lab-27), 1)
        if p is not None:
            w,y,d = p
            if d < 0:
                yield a,b,w,19+y//2

def crawl(wide, reserve=frozenset()):
    q = [(0,0,0,-1)]
    seen = set(q)
    for state in q:
        for after in expand(*state, wide):
            a,b,c,lab = after
            if wide and 3<=lab<11 and (b,c,0,min(2,lab-3)) in reserve:
                continue
            if after not in seen:
                seen.add(after)
                q.append(after)
    return q

def stable(allowed):
    """Maximal postfixed subset of the narrow search staying in 'allowed'."""
    q = [(0,0,0,-1)]
    q.extend([(u,0,0,level(y)) for h in [2,4]
              for u,y,d in [pair(0,h,1)] if d<0])
    seen = set(q)
    pred = defaultdict(list)
    for state in q:
        for after in expand(*state, False):
            if after not in seen:
                seen.add(after)
                q.append(after)
            pred[after].append(state)
    bad = [z for z in q if z[1] not in allowed or z[3]<0]
    reject = set(bad)
    for z in bad:
        for prev in pred[z]:
            if prev not in reject:
                reject.add(prev)
                bad.append(prev)
    return seen-reject

def collect():
    big = crawl(True)
    allowed = {c for _,_,c,_ in big}
    print("unprojected states",len(big),"endpoints",len(allowed))
    assert len(big)==1331099 and len(allowed)==153
    del big
    reserve = stable(allowed)
    reduced = crawl(True,reserve)
    rows = defaultdict(lambda: defaultdict(list))
    for wide,q in ((True,reduced),(False,reserve)):
        for a,b,c,j in q:
            if j>=0:
                rows[wide,b,c][j].append(a)
            else:
                rows[wide,b,c]
    print("wide",len(reduced),"reserve",len(reserve),"rows",len(rows),
          "max lane",max(len(s) for d in rows.values() for s in d.values()))
    assert (len(reduced), len(reserve), len(rows)) == (356111,63340,3293)
    return allowed,rows

def packed(values):
    z = 0
    for a in sorted(values, reverse=True):
        z = (z << 15) | a
    return f"decode {len(values)} {hex(z)}"

def tree(keys, name):
    if len(keys) == 1:
        return name(keys[0])
    mid = len(keys) // 2
    lo, hi = keys[:mid], keys[mid:]
    return f"(if b < {hi[0]} then {tree(lo,name)} else {tree(hi,name)})"


def order(key):
    w,b,c = key
    return (int(w)<<30) + (c<<15) + b

def lean_key(key):
    w,b,c = key
    return f"⟨{str(w).lower()},{b},{c}⟩"

NS = "LangtonsAnt.ExposedColumn.Trio.Certified"

def module(out,name,imports,body):
    header = [f"import {i}" for i in imports]+["",f"namespace {NS}",""]
    (out / f"{name}.lean").write_text("\n".join(header+body+["",f"end {NS}",""]))

def emit(out, block=120):
    allowed,rows=collect()
    keys=sorted(rows,key=order)
    groups=[]
    info=[]
    for j in range(0,len(keys),block):
        ids=list(range(j,min(j+block,len(keys))))
        seq=[order(keys[i]) for i in ids]
        index={order(keys[i]):i for i in ids}
        lines=[]
        for i in ids:
            lanes=rows[keys[i]]
            lines.append(f"def val{i} (t : Nat) : Nat :=")
            for t,vals in sorted(lanes.items()):
                lines.append(f"  if t={t} then {packed(vals)} else")
            lines+=["  0",""]
            info.append((i,*map(int,keys[i]),len(lanes),sum(map(len,lanes.values())),
                         sum(len(v) for t,v in lanes.items() if t<3)))
        lines += [f"def loc{j} (b : Nat) : Nat :=",
                  "  "+tree(seq,lambda n: str(index[n])), "",
                  f"def choose{j} (b : Nat) : Key :=",
                  "  "+tree(ids,lambda i:lean_key(keys[i])), "",
                  f"def data{j} (b : Nat) : Nat → Nat :=",
                  "  "+tree(seq,lambda n:f"val{index[n]}")]
        mod=f"TriRows{j:04d}"
        module(out,mod,["TriDecode"],lines)
        groups.append((mod,j,seq[0]))
    loc={k:j for _,j,k in groups}
    main=["def locate (k : Key) : Nat :=","  let b := k.order",
          "  "+tree(list(loc),lambda n:f"loc{loc[n]} b"),"",
          "def select (b : Nat) : Key :=",
          "  "+tree(list(loc.values()),lambda n:f"choose{n} b"),"",
          "def data (k : Key) : Nat → Nat :=","  let b := k.order",
          "  "+tree(list(loc),lambda n:f"data{loc[n]} b"),"",
          f"def permit : Nat := {hex(sum(1<<n for n in allowed))}","",
          f"def codes : List Nat := [{','.join(map(str,sorted(allowed)))}]","",
          f"def table : Table := ⟨permit,{len(rows)},locate,select,data⟩"]
    module(out,"TriData",[g[0] for g in groups],main)
    (out/"lanes.txt").write_text("".join(" ".join(map(str,r))+"\n" for r in info))
    print("wrote",len(groups),"row modules")
    return info

def packets(out,info):
    intervals=[]
    start=cost=0
    for i,w,b,c,n,count,ext in info:
        z = 5 + 2*n + count//23 + 18*(ext>0)
        if i>start and (z+cost>210 or i-start>=20):
            intervals.append((start,i))
            start=i
            cost=0
        cost+=z
    intervals.append((start,len(info)))
    imports=[]
    for i,(lo,hi) in enumerate(intervals):
        name=f"TriLeaf{i:04d}"
        imports.append(name)
        module(out,name,["TriData","TriCover"],[
            "set_option maxHeartbeats 50000000",
            "set_option maxRecDepth 4096",
            f"theorem leaf{i} : Block table {lo} {hi} :=",
            f"  packet_block table {lo} {hi} (by decide +kernel)"])
    lines = ["set_option maxHeartbeats 16000000","set_option maxRecDepth 4096",""]
    def merge(i,j):
        if i+1==j:
            return f"leaf{i}"
        mid=(i+j)//2
        lo,hi=intervals[i][0],intervals[j-1][1]
        left,right=merge(i,mid),merge(mid,j)
        name=f"group{i}_{j}"
        lines.extend([f"theorem {name} : Block table {lo} {hi} :=",
                      f"  Block.append {left} {right}", ""])
        return name
    name=merge(0,len(intervals))
    lines.extend(["theorem closed : Closed table :=",
                  f"  close (by decide +kernel) {name}", "", "#print axioms closed"])
    module(out,"TriAll",imports,lines)
    print("kernel packets",len(intervals))
    return intervals

def generate(out):
    return packets(out,emit(out))

if __name__=="__main__":
    generate(Path(__file__).resolve().parent)
