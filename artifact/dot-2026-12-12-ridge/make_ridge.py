#!/usr/bin/env python3
"""Untrusted generator of layered lower-corner certificates.

Prune a triangle to the states which can still reach a high-index first
floor contact, then add one row. Safe suffixes forget the new row. For
the last row, group all admissible top words in a single bit vector for
each entry direction and port. Lean validates the output independently.
"""
import sys
from pathlib import Path

NS = "LangtonsAnt.Oblique.Ridge.Data"

from collections import defaultdict,Counter
from functools import lru_cache
# q = distance of left boundary x-h=q from top physical row.
def bit(x,h):return 1<<(13*(x-h)+h)
def drop(q,z):return (z>>(13*q))<<(13*q)
def inner(q,z,p):
 x=p+q;h=p;d=2;a=z
 for k in range(180):
  if x>12:return 'ok',0,0,k
  if h==0:return 'fail' if x>=7 else 'ok',0,0,k
  if x<h+q:
   assert d==0 and h%2==0
   return 'up',a,h,k
  v=bit(x,h)
  d=(d+(3 if a&v else 1))%4
  a^=v
  if d%2:x+=2-d
  h+=1 if d<2 else -1
 raise Exception('fuel')

def prior(q,old):
 seen={0};todo=[0];bad=set();back=defaultdict(list)
 for b in todo:
  for p in range(2,13-q,2):
   res,a,h,k=inner(q,b,p)
   if res=='up':
    if old is not None and drop(q+1,a) not in old:continue
    back[a].append(b)
    if a not in seen:
     seen.add(a);todo.append(a)
   if res=='fail':bad.add(b)
 B=list(bad)
 for b in B:
  for a in back[b]:
   if a not in bad:bad.add(a);B.append(a)
 return seen-bad,bad

def generate():
 G={};old=None
 for q in (3,2,1):G[q],old=prior(q,old)
 L=defaultdict(lambda:[0]*7);H={};vis=set();todo=[]
 def add(q,z,w=0,t=0):
  if (q,z,w,t) in vis:return
  vis.add((q,z,w,t));todo.append((q,z,w,t))
  L[q,z][t>>1]|=1<<w
 @lru_cache(maxsize=None)
 def transfer(q,z,p):
  res,b,h,k=inner(max(q,1),z,p)
  if res=='fail':raise ValueError((q,z,p))
  if res=='ok':return 4,0,0,k
  for j in range(3,max(q,1)-1,-1):
   if drop(j,b) in G[j]:return j,drop(j,b),0,k
  assert q==0
  return 0,b,h,k
 def leave(q,z,p,w):
  rq,rz,rt,k=transfer(q,z,p)
  H[q,z,p]=rq,rz,rt,k
  if rq==4:return
  if rq==0:add(0,rz,w,rt)
  else:add(rq,rz)
 add(0,0)
 for q,z,w,t in todo:
  if q:
   for p in range(2,13-q,2):leave(q,z,p,w)
  else:
   for p in ([t] if t else range(2,13,2)):
    e=bool(w&(1<<(p-1)))^bool(t)
    x=p+(1 if e else -1)
    if x>12:continue
    down=e^bool(w&(1<<(x-1)))
    u=w^(1<<(x-1))^(1<<(p-1))
    if not down:add(0,z,u)
    elif x>1:leave(q,z,x-1,u)
 print('rows',len(L),Counter(q for q,z in L),'states',len(todo))
 print('moves',len(H),Counter(q for q,z,p in H),'steps',sum(h[3] for h in H.values()),max(h[3] for h in H.values()))
 print('top masks',len({x for l in L.values() for x in l}),len({x for l in L.values() for x in l if x}))
 return L,H

def emit(out, name, deps, body):
    with (out / (name + ".lean")).open("x", encoding="utf-8") as stream:
        stream.writelines(f"import {mod}\n" for mod in deps)
        stream.write(f"\nnamespace {NS}\nopen LangtonsAnt.WidthTen (BlockSpan)\n\n")
        stream.write("set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n")
        stream.write(body + f"\nend {NS}\n")


def tree(lo, hi, name):
    if hi == lo + 1:
        return name(lo)
    mid = (lo + hi) // 2
    return f"(bif Nat.blt j {mid} then {tree(lo,mid,name)} else {tree(mid,hi,name)})"


def blocks(out, xs, width, group_size, stem, ty, build):
    deps, count = [], (len(xs)+width-1)//width
    for g, lo in enumerate(range(0, count, group_size)):
        hi = min(count, lo + group_size)
        mod = f"Ridge{stem}{g:04d}"
        defs = []
        for i in range(lo, hi):
            obj = build(xs[i*width:(i+1)*width])
            defs.append(f"def v{stem}{i:05d} : {ty} := {obj}\n")
        choice = tree(lo, hi, lambda i: f"v{stem}{i:05d}")
        var = "j" if hi > lo+1 else "_j"
        defs.append(f"def read{stem}{g:04d} ({var} : Nat) : {ty} := {choice}\n")
        emit(out, mod, ["RidgePacked"], "\n".join(defs))
        deps.append(mod)
    # First select a group with the absolute block number. The
    # selected group then compares with its own internal boundaries.
    def select(a,b):
        if b-a == 1:
            return f"read{stem}{a:04d} j"
        m = (a+b)//2
        return f"(bif Nat.blt j {m*group_size} then {select(a,m)} else {select(m,b)})"
    top = select(0,len(deps))
    return deps, f"def lookup{stem} (j : Nat) : {ty} := {top}\n"



def joined(names):
    if len(names)==1:return names[0]
    m=len(names)//2
    return f"(BlockSpan.join {joined(names[:m])} {joined(names[m:])})"

def fill(out):
    out.mkdir(parents=True,exist_ok=True)
    S,H=generate()
    keys=sorted(S)
    assert keys[0]==(0,0)
    ids={key:i for i,key in enumerate(keys)}
    lanes=sorted({v for row in S.values() for v in row})
    assert len(keys)<=65536 and len(lanes)<=2048
    slots={v:i for i,v in enumerate(lanes)}
    packed=[]
    for (q,z) in keys:
        assert z.bit_length()<=169
        word=q+(z<<2)
        for u in range(5):
            t=H.get((q,z,2*u+2),(4,0,0,0))
            word+=ids.get(t[:2],0)<<(171+16*u)
        for j,v in enumerate(S[q,z]):word+=slots[v]<<(251+11*j)
        packed.append(word)
    valdeps,getval=blocks(out,lanes,1,512,"Values","Nat",lambda xs:hex(xs[0]))
    rowdeps,getrow=blocks(out,packed,32,192,"Records","Nat",
                           lambda xs:hex(sum(v<<(336*j) for j,v in enumerate(xs))))
    data=f"""def n : Nat := {len(keys)}
{getval}
{getrow}
def data : Packed.Data := ⟨n,lookupRecords,lookupValues⟩
"""
    emit(out,"RidgeData",valdeps+rowdeps,data)
    chunks=[];proofs=[]
    # Small reductions on the more costly top layer; unlike the
    # passive rows each of these checks all four top-bit pairs.
    active=sum(q==0 for q,_ in keys)
    lo=0
    while lo<len(keys):
        size=192 if lo<active else 384
        stride=8 if lo<active else 16
        hi=min(lo+size,active if lo<active else len(keys))
        names=[];body=[]
        for x in range(lo,hi,stride):
            count=min(stride,hi-x)
            title=f"piece{x:05d}"
            names.append(f"(Packed.span {title})")
            body.append(f"theorem {title} : Packed.runBlock data {x} {count} = true := by\n  decide +kernel")
        name=f"ok{len(chunks):04d}"
        body.append(f"theorem {name} : BlockSpan (Packed.claim data) {lo} {hi} :=\n  {joined(names)}")
        target=f"RidgeChunk{len(chunks):04d}"
        emit(out,target,["RidgeData"],"\n\n".join(body))
        chunks.append(target)
        proofs.append(name)
        lo=hi
    emit(out,"RidgeFinal",chunks,f"""theorem allRows : BlockSpan (Packed.claim data) 0 n :=
  {joined(proofs)}

theorem certified : Closed (Packed.rows data) :=
  Packed.sound (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) allRows

#print axioms certified
""")
    print("modules",len(chunks),"rows",len(keys),"lanes",len(lanes))

if __name__=="__main__":fill(Path(sys.argv[1]))
