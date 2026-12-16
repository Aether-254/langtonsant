#!/usr/bin/env python3
"""Generate the three Lace certificates. Python is not trusted."""
import argparse
from collections import deque
from pathlib import Path

DIR = [(1,0),(0,-1),(-1,0),(0,1)]
NS = 'LangtonsAnt.Basin.Lace'
OPTS = 'set_option maxHeartbeats 5000000\nset_option maxRecDepth 8000\n'
def bit(x,y):
    if not (0<=x<12 and -3<=y<=12):
        raise ValueError('out of bounds: '+str((x,y)))
    return 1 << (16*((x-1)%12)+y+3)

def step(x,y,d,m,t):
    d = (d+(-1 if m&t else 1))%4
    return x+DIR[d][0],y+DIR[d][1],d,m^t

def group(weights,limit,cap):
    out = [0]
    total = 0
    for i,w in enumerate(weights):
        if i>out[-1] and (total+w>limit or i-out[-1]>=cap):
            out.append(i)
            total=0
        total+=w
    out.append(len(weights))
    return list(zip(out,out[1:]))

def census(r,a,width,rate):
    q=deque([(0,0)])
    seen=set(q)
    rows=[]
    while q:
        m0,u0=q.popleft()
        moves=word=0
        for h in range(a,r,2):
            x,y,d,m,u=0,h,0,m0,u0
            j=0
            for k in range(256):
                if x<0:
                    if (m,u) not in seen:
                        seen.add((m,u))
                        q.append((m,u))
                    break
                if x==0 and not (0<=y<r):
                    break
                t=bit(x,y)
                if x>=width:
                    raise ValueError('insufficient horizon')
                u|=t
                x,y,d,m=step(x,y,d,m,t)
                moves+=1
                j=next((c for c in range(1,width) if r+(u%2**(16*c)).bit_count()>=rate*(c+1)),0)
                if j:
                    k+=1
                    break
            else:
                raise ValueError('launch too long')
            if k>=256:
                raise ValueError('instruction overflow')
            word|=(k*8+j) << (11*(h//2))
        rows.append((m0,u0,word,moves))
    rows.sort()
    if len({b for b,v,w,c in rows})!=len(rows):
        raise ValueError('ink masks not unique')
    return rows

def side(r,w,q,a):
    rows=census(r,a,w,q)
    costs=[c for b,v,p,c in rows]
    cuts=group(costs,96,12)
    print(f'{r}{w}{q}/{a}: {len(rows)} rows, {sum(costs)} moves, {len(cuts)} slices')
    def leaf(i,j):
        if j==i+1:
            m,u,w,_=rows[i]
            return f'(.row {hex(m)} {hex(u)} {hex(w)})'
        k=(i+j)//2
        return f'(.fork {hex(rows[k][0])}\n  {leaf(i,k)}\n  {leaf(k,j)})'
    def anchor(k):
        return hex(rows[cuts[k][0]][0])
    def tree(i,j):
        if j==i+1:
            return f's{int(i):03d}'
        k=(i+j)//2
        return f'(.fork {anchor(k)}\n  {tree(i,k)} {tree(k,j)})'
    def join(i,j):
        if j==i+1:
            return f'v{int(i):03d}'
        k=(i+j)//2
        return f'(combine {join(i,k)} {join(k,j)} {anchor(k)})'
    src=f'\nnamespace S{a}\n\n'
    for k,(i,j) in enumerate(cuts):
        src+=f'def s{k:03d} : Oct.Tree :=\n  {leaf(i,j)}\n'
    src+=f'\ndef index : Oct.Tree :=\n  {tree(0,len(cuts))}\n\n'
    for k in range(len(cuts)):
        src+=f'theorem v{k:03d} : verify index {r} {w} {q} {a} s{k:03d}=true := by decide +kernel\n'
    src+=f'theorem zero : index.find 0 0=true := by decide +kernel\n'
    src+=f'theorem complete : verify index {r} {w} {q} {a} index=true :=\n  {join(0,len(cuts))}\n'
    return src+f'\nend S{a}\n'

def generate():
    for r,w,q in [(5,5,6),(5,7,7),(6,7,7)]:
        tag=f'{r}{w}{q}'
        ns=f'{NS}.T{tag}'
        src='import BasinLaceBand\n\n'+f'namespace {ns}\n\n'+OPTS
        src+=side(r,w,q,0)+side(r,w,q,1)
        src+=f'\ntheorem closed : Closed {r} {w} {q} := by\n'
        src+='  intro a hl hu\n  rcases show a=0 ∨ a=1 by omega with rfl|rfl\n'
        src+='  · exact ⟨S0.index,S0.zero,S0.complete⟩\n  · exact ⟨S1.index,S1.zero,S1.complete⟩\n'
        if tag=='556':
            src+='\ntheorem small : Small := by\n  constructor <;> decide +kernel\n'
        src+=f'\nend {ns}\n'
        yield f'BasinLaceTree{tag}',src

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output',type=Path,help='write to a clean directory instead of comparing')
    ap.add_argument('--direct',action='store_true',help='compare in cwd (default)')
    args=ap.parse_args()
    names=[]
    size=0
    for name,src in generate():
        if name in names:
            raise ValueError('duplicate module')
        names.append(name)
        size+=len(src.encode('utf-8'))
        path=name+'.lean'
        if args.output:
            args.output.mkdir(exist_ok=True,parents=True)
            (args.output/path).write_text(src,encoding='utf-8')
        elif Path(path).read_text(encoding='utf-8')!=src:
            raise SystemExit('changed '+path)
    print(len(names),'modules;',size,'source bytes')

if __name__=='__main__':
    main()
