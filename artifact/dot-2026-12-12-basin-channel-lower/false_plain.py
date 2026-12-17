#!/usr/bin/env python3
"""Untrusted deterministic lower-sign plain Channel data and one guarded cluster."""
from collections import deque
from pathlib import Path
import argparse

NS='LangtonsAnt.Basin.Cape.Channel.T90'
OPT='set_option maxHeartbeats 5000000\nset_option maxRecDepth 8000\n'
DIR=((1,0),(0,-1),(-1,0),(0,1))
INIT=(4,6,8)
def bit(x,y):
    if not (-1<=x<12 and -11<=y<=20):
        raise ValueError('invalid point '+str((x,y)))
    return 1 << (32*(x+1)+y+11)
def conflict(x,y):
    mask=0
    if -1<=x<12:
        for z in range(-11,21):
            if abs(y-z)>=10:
                mask|=bit(x,z)
    if -11<=y<=20:
        for r in range(-1,12):
            if abs(r-x)>=10:
                mask|=bit(r,y)
    return mask
walls={(x,y):conflict(x,y) for x in range(-1,13) for y in range(-12,22)}
def key(m,u,b):
    if not 0<=u<(1<<416) or not 0<=m<(1<<416):
        raise ValueError('outside the packed sheet')
    return (m<<417)+(u<<1)+int(b)
def census():
    seed=sum(bit(x,k) for x in (0,1) for k in (0,1))
    todo=deque((0,seed,False,h)for h in INIT)
    seen=set(todo)
    rows={}
    total=0
    longest=0
    deep=0
    while todo:
        m,u,b,h=todo.popleft()
        row=(m,u,b)
        x,y,d=0,h,0
        witness=416
        for j in range(2048):
            deep=max(deep,x)
            clash=u & walls[x,y]
            if clash:
                witness=(clash & -clash).bit_length()-1
                if not 0<=witness<416:
                    raise ValueError('invalid conflict')
                break
            if x<0:
                if (x,d)!=(-1,2):
                    raise ValueError('unexpected western return')
                if y in (3,5,7,9):
                    opts=(() if b else ((4,True),)) if y==3 else tuple((r,b)for r in INIT)
                    for r,c in opts:
                        z=(m,u,c,r)
                        if z not in seen:
                            if len(seen)>=2601:
                                raise ValueError('unexpected successor')
                            seen.add(z)
                            todo.append(z)
                break
            if x==0 and not 0<=y<=9:
                break
            if x>=12 or not -11<=y<=20:
                raise ValueError('open trace at '+str((x,y)))
            a=bit(x,y)
            d=(d+(-1 if m&a else 1))&3
            m^=a
            u|=a
            x+=DIR[d][0]
            y+=DIR[d][1]
        else:
            raise ValueError('trace too long')
        total+=j
        longest=max(longest,j)
        g,program,cost=rows.get(row,(0,0,0))
        if g & (1<<h):
            raise ValueError('duplicate instruction')
        rows[row]=(g|(1<<h),program|((512*j+witness)<<(20*h)),cost+j)
    data=sorted((key(*row),*row,*v)for row,v in rows.items())
    if len({r[0]for r in data})!=len(data):
        raise ValueError('duplicate key')
    metrics=(len(data),len(seen),total,deep,longest,max(r[-1] for r in data))
    if metrics!=(895,2601,41687,10,195,246):
        raise ValueError('unexpected metrics '+str(metrics))
    return data
def block(costs):
    cuts=[0]
    used=0
    for i,w in enumerate(costs):
        if i>cuts[-1] and (used+w>98 or i-cuts[-1]>=6):
            cuts.append(i)
            used=0
        used+=w
    cuts.append(len(costs))
    return list(zip(cuts,cuts[1:]))
def table():
    data=census()
    spans=block([r[-1]for r in data])
    costs=[sum(r[-1] for r in data[i:j])for i,j in spans]
    return data,spans,costs

def sample(costs):
    peak=costs.index(max(costs))
    if costs[peak]!=246:
        raise ValueError('maximum cost mismatch')
    # The longest individual row and probes distributed through the tree.
    best=[peak]
    used=costs[peak]
    order=[i*len(costs)//11 for i in range(11)]+list(range(len(costs)))
    for k in order:
        if k not in best and used+costs[k]<=900 and len(best)<12:
            best.append(k)
            used+=costs[k]
    if len(best)<5 or not 720<=used<=900:
        raise ValueError('cluster not representative or above cap')
    return sorted(best),used

def claims(group,starts=False):
    header=f'import BasinChannelData90\n\nnamespace {NS}\n\n{OPT}\n'
    start='theorem initial_ok : starts false .plain index=true := by decide +kernel\n' if starts else ''
    body=''.join(f'theorem v{k:03d} : verify false false .plain index s{k:03d}=true := by decide +kernel\n'for k in group)
    return header+start+body+f'\nend {NS}\n'

def files():
    data,spans,costs=table()
    cluster,n=sample(costs)
    pick=costs.index(max(costs))
    print('sample',cluster,'cost',n,'of',sum(costs),'rows',sum(spans[i][1]-spans[i][0]for i in cluster))
    def leaf(i,j):
        if j==i+1:
            _,m,u,b,g,prog,_=data[i]
            return f"(.row {hex(m)} {hex(u)} {str(b).lower()} {hex(g)} {hex(prog)})"
        k=(i+j)//2
        return f"(.fork {hex(data[k][0])}\n  {leaf(i,k)}\n  {leaf(k,j)})"
    def tree(i,j):
        if j==i+1:
            return f"s{i:03d}"
        k=(i+j)//2
        return f"(.fork {hex(data[spans[k][0]][0])}\n  {tree(i,k)} {tree(k,j)})"
    print('895 rows, 2601 launches, 41687 moves;',len(spans),'slices;',
          'pilot',pick,'row',spans[pick][0], 'entries',data[spans[pick][0]][4].bit_count())
    header=f'namespace {NS}\n\n'+OPT+'\n'
    footer=f'\nend {NS}\n'
    src='import BasinChannelPlan\n\n'+header
    for k,(i,j) in enumerate(spans):
        src+=f'def s{k:03d} : Plan :=\n  {leaf(i,j)}\n'
    src+='\ndef index : Plan :=\n  '+tree(0,len(spans))+'\n'
    yield 'BasinChannelData90',src+footer
    yield 'BasinChannelSample90',claims(cluster,True)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output',type=Path)
    ap.add_argument('--direct',action='store_true')
    args=ap.parse_args()
    for name,src in files():
        print(name,len(src.encode('utf-8')),'source bytes')
        path=name+'.lean'
        if args.output:
            args.output.mkdir(exist_ok=True,parents=True)
            (args.output/path).write_text(src,encoding='utf-8')
        elif Path(path).read_text(encoding='utf-8')!=src:
            raise SystemExit('changed '+path)
if __name__=='__main__':
    main()
