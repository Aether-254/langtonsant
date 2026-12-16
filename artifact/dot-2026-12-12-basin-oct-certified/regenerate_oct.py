#!/usr/bin/env python3
"""Generate the split and contiguous Oct certificates. Python is not trusted."""
import argparse
from collections import deque
from pathlib import Path

DIR = [(1,0),(0,-1),(-1,0),(0,1)]
NS = 'LangtonsAnt.Basin.Oct'
OPTS = 'set_option maxHeartbeats 5000000\nset_option maxRecDepth 8000\n'
FORMS = [('Two','two',2,-1),('Three','three',3,-1),('Four','four',4,-1),
         ('Five','five',5,-1),('Hole2','(puncture 2)',8,2),
         ('Hole5','(puncture 5)',8,5),('Empty','empty',0,-1)]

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

def sections(a,height,hole):
    q = deque([0])
    seen = set(q)
    rows = []
    while q:
        m0 = q.popleft()
        moves=0
        for h in range(a,height,2):
            if h==hole:
                continue
            x,y,d,m = 0,h,0,m0
            for _ in range(140):
                if x<0:
                    if m not in seen:
                        seen.add(m)
                        q.append(m)
                    break
                if x==0 and (y<0 or y>=height or y==hole):
                    break
                x,y,d,m=step(x,y,d,m,bit(x,y))
                moves+=1
            else:
                raise ValueError('launch too long')
        rows.append((m0,moves))
    return rows

def nursery():
    for name,form,height,hole in FORMS:
        src = f'import BasinOctPanel\n\nnamespace {NS}\n\n'+OPTS
        for a in (0,1):
            rows=sections(a,height,hole)
            costs=[w for m,w in rows]
            mask=0
            for m,w in rows:
                mask |= m
            cuts=group(costs,136,12)
            print(f'{name}{a}: {len(rows)} rows, {sum(costs)} moves, {len(cuts)} slices')
            var=f'{name}{a}'
            src+=f'\ndef rows{var} : List Nat := [\n  '+',\n  '.join(hex(m) for m,w in rows)+']\n'
            src+=f'def bits{var} := {hex(mask)}\n'
            src+=f'theorem marked{var} : marked {form} bits{var}=true := by decide +kernel\n'
            for i,j in cuts:
                src+=f'theorem piece{var}_{i} : segment {form} {a} bits{var} rows{var} {i} {j-i}=true := by decide +kernel\n'
            def join(l,r):
                if r==l+1:
                    return f'piece{var}_{cuts[l][0]}'
                k=(l+r)//2
                return (f'(join (j:={cuts[k][0]-cuts[l][0]}) (k:={cuts[r-1][1]-cuts[k][0]}) '
                        f'{join(l,k)} {join(k,r)})')
            src+=f'theorem valid{var} : Valid {form} {a} bits{var} rows{var}=true :=\n'
            src+=f'  done_list (k:={len(rows)}) (by decide) marked{var} (by decide)\n    {join(0,len(cuts))}\n'
        src+=f'\ntheorem ready{name} : Ready {form} := signs valid{name}0 valid{name}1\n'
        yield f'BasinOctPiece{name}',src+f'\nend {NS}\n'

def census(r,a):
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
                if r==6 and x>=9:
                    raise ValueError('six-height overreach')
                u|=t
                x,y,d,m=step(x,y,d,m,t)
                moves+=1
                j=next((c for c in range(1,8) if r+(u%2**(16*c)).bit_count()>=8*(c+1)),0)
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

def files(r,a):
    rows=census(r,a)
    groupid=f'{r}{a}'
    ns=f'{NS}.T{groupid}'
    costs=[c for b,v,w,c in rows]
    cuts=group(costs,154,24)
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
    src='import BasinOctTree\n\n'+header
    for k,(i,j) in enumerate(cuts):
        src+=f'def s{k:03d} : Tree :=\n  {leaf(i,j)}\n'
    src+=f'\ndef index : Tree :=\n  {tree(0,len(cuts))}\n'
    name=f'BasinOctData{groupid}'
    yield name,src+footer
    loads=[sum(costs[i:j]) for i,j in cuts]
    packs=group(loads,1700,20)
    imports=[]
    for j,(beg,end) in enumerate(packs):
        print(f'proof {groupid}_{j:02d}: {sum(loads[beg:end])} moves, {end-beg} slices')
        path=f'BasinOctProof{groupid}_{j:02d}'
        imports.append(path)
        src=f'import {name}\n\n'+header
        for k in range(beg,end):
            src+=f'theorem v{k:03d} : verify index {r} {a} s{k:03d}=true := by decide +kernel\n'
        yield path,src+footer
    src=''.join('import '+imp+'\n' for imp in imports)+'\n'+header
    src+=f'theorem zero : index.find 0 0=true := by decide +kernel\n'
    src+=f'theorem complete : verify index {r} {a} index=true :=\n  {join(0,len(cuts))}\n'
    yield f'BasinOctGate{groupid}',src+footer

def generate():
    yield from nursery()
    for r,a in ((6,0),(6,1),(7,0),(7,1)):
        yield from files(r,a)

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

