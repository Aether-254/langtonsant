#!/usr/bin/env python3
"""Generate independent kernel checks of a span-twelve projected roster.
The non-trusted input is the little-endian binary output of make_twelve_rows.
A benchmark restricts proof obligations to a prefix but retains each real
successor row with checked, remapped indices; it emits no final theorem.
"""
import argparse
from pathlib import Path
from struct import Struct

NS = "LangtonsAnt.Twelve.Certified"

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
        mod = f"TwelveData{stem}{g:04d}"
        defs = []
        for i in range(lo, hi):
            obj = build(xs[i*width:(i+1)*width])
            defs.append(f"def v{stem}{i:05d} : {ty} := {obj}\n")
        choice = tree(lo, hi, lambda i: f"v{stem}{i:05d}")
        var = "j" if hi > lo+1 else "_j"
        defs.append(f"def read{stem}{g:04d} ({var} : Nat) : {ty} := {choice}\n")
        emit(out, mod, ["TwelvePack"], "\n".join(defs))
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



HEAD = Struct("<32H18I")
SIZE = Struct("<H")


def records(path):
    with path.open("rb") as f:
        while (header := f.read(HEAD.size)):
            data = HEAD.unpack(header)
            if max(data[:32])>=8192:
                raise ValueError("column overflow")
            z = sum(c << (13*i) for i,c in enumerate(data[:32]))
            codes = []
            for i in range(32,50,3):
                dest,kind,y = data[i:i+3]
                tag = 15 if kind==1 else y+1 if kind==6 else 0
                if kind>6 or (kind==6 and tag>=15):
                    raise ValueError("bad edge")
                codes.append(16*dest+tag)
            lanes = []
            for _ in range(7):
                count, = SIZE.unpack(f.read(2))
                raw = f.read(count*2)
                if len(raw)!=count*2:
                    raise ValueError("truncated mask")
                value = 0
                low = raw[0]&1 if raw else 0
                for (a,) in SIZE.iter_unpack(raw):
                    if a>=8192 or a&1!=low or a.bit_count()%2:
                        raise ValueError("noncanonical lane")
                    value |= 1 << ((a>>1)&2047)
                if value.bit_count()!=count:
                    raise ValueError("duplicate compressed state")
                lanes.append((low,value))
            yield z,lanes,codes


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--size",type=int,default=128)
    ap.add_argument("--piece",type=int,default=16)
    ap.add_argument("--dict-size",type=int,default=32)
    ap.add_argument("--group-size",type=int,default=32)
    ap.add_argument("--budget",type=int,default=217)
    ap.add_argument("--bench",type=int)
    args = ap.parse_args()
    out = args.output
    w,d,g,k = args.size,args.dict_size,args.group_size,args.budget
    if min(w,d,g,k,args.piece)<=0 or (args.bench is not None and args.bench<=0):
        ap.error("positive sizes required")
    keep = set(range(args.bench)) if args.bench else None
    raw = []
    ids = {0:0}
    heads = {}
    for i,(z,lanes,codes) in enumerate(records(args.input)):
        if keep is not None:
            if i<args.bench:
                keep.update(c//16 for c in codes)
            if i not in keep:
                continue
        heads[i] = len(raw)
        raw.append((z,tuple((lo,ids.setdefault(v,len(ids))) for lo,v in lanes),codes))
        if keep is not None and i>=args.bench and len(heads)==len(keep):
            break
    n = len(raw)
    verify = args.bench or n
    if not n or raw[0][0] or verify>n:
        ap.error("empty or malformed input")
    values = sorted(ids)
    mapping = {ids[x]:i for i,x in enumerate(values)}
    rows = []
    for i,(z,lanes,codes) in enumerate(raw):
        target = [16*heads[c//16]+c%16 for c in codes] if i<verify else [0]*6
        rows.append((z,*(2*mapping[idx]+lo for lo,idx in lanes),*target))
    out.mkdir(parents=True,exist_ok=True)
    valdeps,getval = blocks(out, values, d,g,"Values","Slot",pack)
    maketable = lambda block: "⟨" + ",\n    ".join(pack(c) for c in zip(*block)) + "⟩"
    tabledeps,gettable = blocks(out, rows, w,g,"Table","PackedBlock",maketable)
    data = f"""def width : Nat := {w}
def dictWidth : Nat := {d}
def size : Nat := {n}
def budget : Nat := {k}
{getval}
{gettable}
def rows := decodeRow width dictWidth lookupTable lookupValues
def target := decodeTarget width lookupTable
def checkRow := rowCheck gateVector (replay budget) size rows target
"""
    emit(out,"TwelveDataLookup",valdeps+tabledeps+["TwelveRun","TwelveGateVector"],data)
    proofmods,proofnames = [],[]
    for j,start in enumerate(range(0,verify,w)):
        mod = f"TwelveDataChunk{j:05d}"
        emit(out,mod,["TwelveDataLookup"],certify(start,min(start+w,verify),args.piece,j))
        proofmods.append(mod)
        proofnames.append(f"span{j:05d}")
    if not args.bench:
        final = f"""theorem allRows : Span checkRow 0 size :=
  {adjacent(proofnames)}

theorem checkedRoster : Roster (RowAt rows size) gateVector (replay budget) :=
  roster_of_span (target:=target) (by decide) (by decide +kernel) (by decide +kernel) allRows

#print axioms allRows
#print axioms checkedRoster
"""
        emit(out,"TwelveDataFinal",proofmods,final)
    print(f"rows={n} checked={verify} dictionary={len(values)} dataModules={len(valdeps)+len(tabledeps)} "
          f"proofChunks={len(proofmods)} bytes={sum(p.stat().st_size for p in out.glob('*.lean'))}")


if __name__ == "__main__":
    main()

