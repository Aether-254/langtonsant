#!/usr/bin/env python3
"""Generate a kernel proof prefix with references into the checked energy-17 base table.

Rows here store raw leading-column masks, not the base parity compression:
a single tracked roof flip can change the parity of the leading column.
"""
import argparse
from pathlib import Path
from struct import Struct

NS = "LangtonsAnt.Twelve.Energy.Raised.Certified"

def emit(out, name, deps, body):
    with (out / (name + ".lean")).open("x", encoding="utf-8") as stream:
        stream.writelines(f"import {mod}\n" for mod in deps)
        stream.write(f"\nnamespace {NS}\n\n")
        stream.write("set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n")
        stream.write(body + f"\nend {NS}\n")


def pack(xs):
    w = max(x.bit_length() for x in xs)
    b = sum(x << (w * i) for i, x in enumerate(xs))
    return f"⟨{w}, 0x{b:x}⟩"


def tree(lo, hi, name):
    if hi == lo + 1:
        return name(lo)
    mid = (lo + hi) // 2
    return f"(bif Nat.blt j {mid} then {tree(lo,mid,name)} else {tree(mid,hi,name)})"



def adjacent(names):
    if len(names)==1:
        return names[0]
    m = len(names)//2
    return f"(Span.join {adjacent(names[:m])} {adjacent(names[m:])})"


def certify(start, stop, step, j):
    proofs, names = [], []
    for i in range(start,stop,step):
        count = min(step,stop-i)
        name = f"piece{j:05d}_{len(names):03d}"
        names.append(name)
        proofs.append(f"""private theorem {name} : Span checkRow {i} {i+count} :=
  Span.of_scan (count := {count}) (by decide +kernel)
""")
    proofs.append(f"theorem span{j:05d} : Span checkRow {start} {stop} :=\n  {adjacent(names)}\n")
    return "\n".join(proofs)


def blocks(out, xs, width, group_size, stem, ty, build):
    deps, count = [], (len(xs)+width-1)//width
    for g, lo in enumerate(range(0, count, group_size)):
        hi = min(count, lo + group_size)
        mod = f"TwelveRaised{stem}{g:04d}"
        defs = []
        for i in range(lo, hi):
            obj = build(xs[i*width:(i+1)*width])
            defs.append(f"def v{stem}{i:05d} : {ty} := {obj}\n")
        choice = tree(lo, hi, lambda i: f"v{stem}{i:05d}")
        var = "j" if hi > lo+1 else "_j"
        defs.append(f"def read{stem}{g:04d} ({var} : Nat) : {ty} := {choice}\n")
        emit(out, mod, ["TwelveRaisedGlue"], "\n".join(defs))
        deps.append(mod)
    # Group selectors compare a group index. Each selected group then
    # compares its original absolute block numbers.
    def select(a,b):
        if b-a == 1:
            return f"read{stem}{a:04d} j"
        m = (a+b)//2
        return f"(bif Nat.blt j {m*group_size} then {select(a,m)} else {select(m,b)})"
    top = select(0,len(deps))
    return deps, f"def lookup{stem} (j : Nat) : {ty} := {top}\n"



HEAD = Struct("<32H7I")
SIZE = Struct("<H")



def records(path):
    with path.open("rb") as f:
        while (header := f.read(HEAD.size)):
            data=HEAD.unpack(header)
            if max(data[:32])>=8192:
                raise ValueError("column overflow")
            z=sum(c << (13*i) for i,c in enumerate(data[:32]))
            lanes=[]
            for _ in range(10):
                count,=SIZE.unpack(f.read(2))
                value=0
                for (a,) in SIZE.iter_unpack(f.read(2*count)):
                    if a>=8192:
                        raise ValueError("mask overflow")
                    value |= 1<<a
                if value.bit_count()!=count:
                    raise ValueError("duplicate lane or short input")
                lanes.append(value)
            yield z,data[32],lanes,data[33:]


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--size",type=int,default=128)
    ap.add_argument("--piece",type=int,default=8)
    ap.add_argument("--dict-size",type=int,default=16)
    ap.add_argument("--group-size",type=int,default=24)
    args=ap.parse_args()
    out=args.output
    w,d,g=args.size,args.dict_size,args.group_size
    if min(w,d,g,args.piece)<=0:
        ap.error("positive sizes required")
    raw=[]
    ids={0:0}
    wide=0
    for i,(z,q,lanes,codes) in enumerate(records(args.input)):
        if q==17:
            if i!=wide:ap.error("leading-column rows out of order")
            wide+=1
        raw.append((z,q,tuple(ids.setdefault(v,len(ids)) for v in lanes),codes))
    n=len(raw)
    if not n or raw[0][0] or not wide:
        ap.error("empty or malformed input")
    values=sorted(ids)
    mapping={ids[x]:i for i,x in enumerate(values)}
    rows=[(z,q,*(mapping[i] for i in lanes),*codes) for z,q,lanes,codes in raw]
    out.mkdir(parents=True,exist_ok=True)
    valdeps,getval=blocks(out,values,d,g,"Values","Slot",pack)
    maketable=lambda block: "⟨"+",\n    ".join(pack(c) for c in zip(*block))+"⟩"
    tabledeps,gettable=blocks(out,rows,w,g,"Table","Block",maketable)
    base="LangtonsAnt.Twelve.Energy.Certified"
    data=f"""def width : Nat := {w}
def dictWidth : Nat := {d}
def newRows : Nat := {n}
def extras : Nat := {wide}
def size : Nat := newRows + {base}.size
def budget : Nat := {base}.budget
{getval}
{gettable}
def front := unpack width dictWidth lookupTable lookupValues
def labels := decodeTarget width lookupTable
def rows := appendRows newRows front {base}.rows
def target := appendHints newRows labels {base}.target
def checkRow := newCheck budget size extras rows target
"""
    emit(out,"TwelveRaisedLookup",["TwelveEnergyLookup"]+valdeps+tabledeps,data)
    proofmods,proofnames=[],[]
    for j,start in enumerate(range(0,n,w)):
        mod=f"TwelveRaisedChunk{j:05d}"
        emit(out,mod,["TwelveRaisedLookup"],certify(start,min(start+w,n),args.piece,j))
        proofmods.append(mod)
        proofnames.append(f"span{j:05d}")
    final=f"""theorem added : Span checkRow 0 newRows :=
  {adjacent(proofnames)}

theorem padded : Padded size budget extras rows target :=
  Raised.extend (by decide : extras ≤ newRows) {base}.allRows added

theorem initial : 0 < extras ∧ extras ≤ size ∧ (rows 0).q = 17 ∧ (rows 0).z = 0 ∧
    (rows 0).top.testBit 0 = true := by decide +kernel

#print axioms added
#print axioms padded
#print axioms initial
"""
    emit(out,"TwelveRaisedFinal",["TwelveEnergyFinal"]+proofmods,final)
    print(f"rows={n} extras={wide} dictionary={len(values)} dataModules={len(valdeps)+len(tabledeps)} "
          f"proofChunks={len(proofmods)} bytes={sum(p.stat().st_size for p in out.glob('*.lean'))}")


if __name__=="__main__":
    main()

