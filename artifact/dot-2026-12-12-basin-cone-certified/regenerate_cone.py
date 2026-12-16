#!/usr/bin/env python3
"""Generate the two signed Cone certificates. Python is not trusted."""
import argparse
from collections import deque
from pathlib import Path

DIR = [(1,0),(0,-1),(-1,0),(0,1)]
NS = 'LangtonsAnt.Basin.Cone'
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

def census(s):
    queue=deque([(0,0)])
    seen=set(queue)
    rows=[]
    def accept(y):
        return (0<=y<=5) if s else (3<=y<=8)
    while queue:
        m0,u0=queue.popleft()
        word=moves=0
        for h in range(int(s),9,2):
            if not accept(h):
                continue
            x,y,d,m,u=0,h,0,m0,u0
            witness=0
            for k in range(256):
                if x<0:
                    if accept(y) and (m,u) not in seen:
                        queue.append((m,u))
                        seen.add((m,u))
                    break
                if x==0 and not 0<=y<=8:
                    break
                t=bit(x,y)
                z=next((i for i in range(-3,13)
                        if abs(i-y)>8 and u&bit(x,i)),None)
                if z is not None:
                    witness=z+3
                    break
                u |= t
                x,y,d,m=step(x,y,d,m,t)
                moves+=1
            else:
                raise ValueError('launch too long')
            word|=(k*16+witness) << (12*(h//2))
        rows.append((m0,u0,word,moves))
    rows.sort()
    if len({b for b,v,w,c in rows})!=len(rows):
        raise ValueError('ink masks not unique')
    return rows

def files(s):
    rows=census(s)
    groupid='81' if s else '80'
    q='true' if s else 'false'
    ns=f'{NS}.T{groupid}'
    costs=[c for b,v,w,c in rows]
    cuts=group(costs,128,16)
    print(f'T{groupid}: {len(rows)} rows, {sum(costs)} moves, {len(cuts)} slices, max slice '
          f'{max(sum(costs[i:j]) for i,j in cuts)}')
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
    header=f'namespace {ns}\n\n'+OPTS+'\n'
    footer=f'\nend {ns}\n'
    src='import BasinConeTest\n\n'+header
    for k,(i,j) in enumerate(cuts):
        src+=f'def s{k:03d} : Oct.Tree :=\n  {leaf(i,j)}\n'
    src+=f'\ndef index : Oct.Tree :=\n  {tree(0,len(cuts))}\n'
    name=f'BasinConeData{groupid}'
    yield name,src+footer
    loads=[sum(costs[i:j]) for i,j in cuts]
    packs=group(loads,2400,22)
    imports=[]
    for j,(beg,end) in enumerate(packs):
        print(f'proof {groupid}_{j:02d}: {sum(loads[beg:end])} moves, {end-beg} slices')
        path=f'BasinConeProof{groupid}_{j:02d}'
        imports.append(path)
        src=f'import {name}\n\n'+header
        for k in range(beg,end):
            src+=f'theorem v{k:03d} : verify index 8 {q} s{k:03d}=true := by decide +kernel\n'
        yield path,src+footer
    src=''.join('import '+imp+'\n' for imp in imports)+'\n'+header
    src+=f'theorem zero : index.find 0 0=true := by decide +kernel\n'
    src+=f'theorem complete : verify index 8 {q} index=true :=\n  {join(0,len(cuts))}\n'
    yield f'BasinConeGate{groupid}',src+footer

def generate():
    yield from files(False)
    yield from files(True)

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
