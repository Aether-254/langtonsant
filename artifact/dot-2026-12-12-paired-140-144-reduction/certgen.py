#!/usr/bin/env python3
from pathlib import Path
import argparse
from functools import cache

def run(P,trace,out,small,large):
    xs=[(f'Paired{P}Replay.chart t true',10),(f'Paired{P}Replay.chart t false',10),
        (f'Paired{P}CutBudget.plan t 14 true',11 if P==140 else 12),
        (f'Paired{P}CutBudget.plan t 14 false',11),
        (f'Paired{P}CutBudget.plan t 16 true',12),
        (f'Paired{P}CutBudget.plan t 18 true',10)]
    body=open(trace).read().splitlines()
    table={}
    for line in body:
        if not line.startswith('T '): raise ValueError(line)
        x,y=line[2:].split(';',1)
        k=tuple(map(int,x.split(',')))
        assert k not in table
        table[k]=[int(z)**2+40 for z in y.split(',') if z]
    for i in range(6): assert (i,) in table
    out.mkdir(parents=True,exist_ok=True)
    ns=f'namespace LangtonsAnt.RankPorts.Paired{P}Replay\nopen Packed ChartWork\n'
    head=ns+'''set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t
'''
    end=f'end LangtonsAnt.RankPorts.Paired{P}Replay\n'
    stem=f'Cert{P}'
    roots=[f'import Paired{P}Replay',f'import Shared27Data','',ns,'abbrev t : Atlas := Shared27.data']
    for i,(plan,n) in enumerate(xs):
        roots.append(f'def p{i} : Work := Work.root ({plan}) {n}')
    roots.append(end)
    (out/f'{stem}Roots.lean').write_text('\n'.join(roots))
    names=[]
    @cache
    def mass(k):
        return 90+sum(c+mass(k+(i,)) for i,c in enumerate(table[k])) if k in table else 0
    def diverge(key,expr,external):
        def walker(i,j,e,t,ext):
            cost=sum(table[key][k]+mass(key+(k,)) for k in range(i,j))
            if cost<=t or i==j:
                if not ext:return 'l'
                name=f'{stem}Job{len(names):04d}'
                names.append((name,cost,key[0]))
                proof=walker(i,j,e,small,False)
                (out/(name+'.lean')).write_text(f'import {stem}Roots\n\n'+head+
                  f'\ntheorem {name} : ({e}).good :=\n  {proof}\n\n'+end)
                return name
            if j==i+1:
                if key+(i,) not in table:return walker(i,j,e,cost,ext)
                return '(d '+diverge(key+(i,),f'({e}).step',ext)+')'
            k=(i+j)//2
            return f'(b {k-i} {walker(i,k,f"({e}).take {k-i}",t,ext)} {walker(k,j,f"({e}).drop {k-i}",t,ext)})'
        return walker(0,len(table[key]),expr,large if external else small,external)
    proofs=[diverge((i,),f'p{i}',True) for i in range(len(xs))]
    s=''.join(f'import {m}\n' for m,_,_ in names)+'\n'+head
    for i,pr in enumerate(proofs):
        s+=f'theorem root_good{i} : p{i}.good :=\n  {pr}\n\n'
    (out/f'{stem}AllJobs.lean').write_text(s+end)
    (out/'order.txt').write_text(''.join(f'{m} {c} {i}\n' for m,c,i in names))
    for i in range(len(xs)):
        rows={k:v for k,v in table.items() if k[0]==i}
        print(i,len(rows),sum(map(len,rows.values())),sum(1 for _,_,j in names if j==i))
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('period',type=int,choices=[140,144])
    a.add_argument('--trace',type=Path,required=True)
    a.add_argument('--out',type=Path,required=True)
    a.add_argument('--small',type=int,default=3500)
    a.add_argument('--large',type=int,default=46000)
    o=a.parse_args(); run(o.period,o.trace,o.out,o.small,o.large)
