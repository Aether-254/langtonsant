#!/usr/bin/env python3
"""Generate exhaustive, untrusted data for the 9-height east-west closure.

The generated proof checks every row/port; no external discovery is trusted.
A row stores the mask and four proposed successors. Successors are compared
to the actual Lean replay output, including the case of a transverse exit.
"""
import argparse
from pathlib import Path

H,W,STEP=9,11,176
YS=(1,3,5,7)
def walk(b,y):
    x,d=0,0
    steps=0
    while True:
        if x<0:return b,steps
        if x>=W: raise RuntimeError("east crossing")
        if not 0<=y<H:return None,steps
        if steps>=STEP:raise RuntimeError("fuel")
        bit=1<<(H*x+y)
        d=(d+(3 if b&bit else 1))%4
        b^=bit
        x+=(1,0,-1,0)[d]
        y+=(0,-1,0,1)[d]
        steps+=1

def rows():
    masks=[0]
    ids={0:0}
    ret=[]
    states=0
    longest=0
    for b in masks:
        rr=[]
        for y in YS:
            v,n=walk(b,y)
            states+=n
            longest=max(longest,n)
            if v is None:
                rr.append(0)
                continue
            if v not in ids:
                ids[v]=len(masks)
                masks.append(v)
            rr.append(ids[v])
        ret.append(rr)
    assert len(masks)==275057 and states==7179802 and longest==171
    return masks,ret

def pack(xs,w):
    n=0
    for x in reversed(xs):
        assert 0<=x<1<<w
        n=(n<<w)|x
    return f"0x{n:x}"

def emit(out,partial,chunk,piece):
    masks,nexts=rows()
    out.mkdir(parents=True,exist_ok=True)
    block=256
    module_blocks=32
    N=len(masks)
    class_="LangtonsAnt.AxialNine.Generated"
    chunks=(N+chunk-1)//chunk
    group_count=(N+block-1)//block
    files=[]
    for g in range(0,group_count,module_blocks):
        name=f"AxialNineData{g//module_blocks:03}"
        files.append(name)
        src=["import AxialNineReplay",f"namespace {class_}","set_option maxRecDepth 4096"]
        for j in range(g,min(g+module_blocks,group_count)):
            l=j*block
            r=min((j+1)*block,N)
            src += [f"def data{j:04} : Nat × Nat := ({pack(masks[l:r],99)}, {pack([v for rr in nexts[l:r] for v in rr],19)})"]
        src += [f"end {class_}"]
        (out/(name+".lean")).write_text("\n".join(src)+"\n",encoding="utf-8")
    def route(lo,hi):
        if hi-lo==1:return f"data{lo:04}"
        mid=(lo+hi)//2
        return f"if g < {mid} then ({route(lo,mid)}) else ({route(mid,hi)})"
    name="AxialNineData"
    src=["import AxialNinePair"]+[f"import {i}" for i in files]+[f"namespace {class_}","set_option maxRecDepth 16000","set_option maxHeartbeats 0",
         f"def size : Nat := {N}",f"def packets (g : Nat) : Nat × Nat := {route(0,group_count)}",
         """def rows (i : Nat) : Row :=
  let p := packets (i / 256)
  let j := i % 256
  ⟨(p.1 >>> (99*j)) % 2^99, fun y => (p.2 >>> (19*(4*j+y/2))) % 2^19⟩""",
         "def checkRow : Nat → Bool := quick 88 size rows",f"end {class_}"]
    (out/(name+".lean")).write_text("\n".join(src)+"\n",encoding="utf-8")
    files.append(name)
    names=[]
    for i in (list(range(chunks)) if not partial else [0,chunks//2,chunks-1]):
        a=i*chunk
        k=min(chunk,N-a)
        m=f"AxialNineChunk{i:05}"
        names.append(m)
        src=[f"import {name}",f"namespace {class_}","set_option maxRecDepth 50000","set_option maxHeartbeats 0","set_option Elab.async false",
        ]
        parts=[]
        for j in range(a,a+k,piece):
            z=min(piece,a+k-j)
            pn=f"part{i:05}_{j-a}"
            src.append(f"private theorem {pn} : Span checkRow {j} {j+z} := Span.of_scan (a:={j}) (k:={z}) (by decide +kernel)")
            parts.append(pn)
        def tree(lo,hi):
            if hi-lo==1:return parts[lo]
            m=(lo+hi)//2
            return f"Span.join ({tree(lo,m)}) ({tree(m,hi)})"
        src += [f"theorem span{i:05} : Span checkRow {a} {a+k} := {tree(0,len(parts))}",f"end {class_}"]
        (out/(m+".lean")).write_text("\n".join(src)+"\n",encoding="utf-8")
    def joins(lo,hi):
        if hi-lo==1:return f"span{lo:05}"
        m=(lo+hi)//2
        return f"Span.join ({joins(lo,m)}) ({joins(m,hi)})"
    (out/"data.txt").write_text("\n".join(files)+"\n")
    (out/"chunks.txt").write_text("\n".join(names)+"\n")
    if not partial:
        src=[f"import {m}" for m in names]+[f"namespace {class_}", "set_option maxRecDepth 100000","set_option maxHeartbeats 0",
        f"theorem allRows : Span checkRow 0 size := {joins(0,chunks)}",
        "theorem safe : LaunchSafe (fun b => ∃ i<size, (rows i).b=b) :=",
        "  launchSafe_of_quick (k:=88) (by decide +kernel) (by decide +kernel) allRows",
        "#print axioms allRows","#print axioms safe",f"end {class_}"]
        (out/"AxialNineFinal.lean").write_text("\n".join(src)+"\n",encoding="utf-8")

if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("out",type=Path)
    cli.add_argument("--benchmark",action="store_true")
    cli.add_argument("--chunk",type=int,default=256)
    cli.add_argument("--piece",type=int,default=64)
    a=cli.parse_args()
    emit(a.out,a.benchmark,a.chunk,a.piece)
