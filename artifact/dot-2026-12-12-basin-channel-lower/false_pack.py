#!/usr/bin/env python3
"""Deterministic lower Channel proofs; checked by Lean, not by this generator."""
from pathlib import Path
import argparse
import false_plain as t
NS=t.NS[:-4]
def groups(ids,costs,amount,cap):
    group=[]
    cost=0
    for k in ids:
        if group and (cost+costs[k]>amount or len(group)==cap):
            yield (group,cost)
            group=[];cost=0
        if costs[k]>amount:
            raise ValueError('excessive single')
        group.append(k);cost+=costs[k]
    if group:yield (group,cost)
def save(name,src,out=None):
    f=Path(name+'.lean')
    if out:
        out.mkdir(parents=True,exist_ok=True)
        (out/f).write_text(src,encoding='utf-8')
    elif f.read_text(encoding='utf-8')!=src:
        raise SystemExit('changed '+name)
def pieces():
    rows,spans,costs=t.table()
    used,amount=t.sample(costs)
    if len(spans)!=488 or used!=[0,5,10,36,44,88,133,177,180,221,266] or amount!=898:
        raise ValueError('sample layout changed')
    rest=[k for k in range(len(costs)) if k not in used]
    packs=list(groups(rest,costs,1400,17))
    if sum(w for _,w in packs)+amount!=41687:
        raise ValueError('move count changed')
    return rows,spans,used,packs
def targets():
    return ([t.NS+'.initial_ok']+[t.NS+f'.v{k:03d}'for k in range(488)]+[t.NS+'.complete']+
            [NS+'.'+n for n in ('lower_plain','lower_checked','lower_rebound','lower_excludes_records')])
def files():
    rows,spans,used,packs=pieces()
    imports=['BasinChannelSample90']
    for u,(grp,cost) in enumerate(packs):
        name=f'BasinChannelPack90_{u:02d}'
        imports.append(name)
        used.extend(grp)
        print(name,len(grp),'slices',cost,'moves')
        yield name,t.claims(grp)
    if sorted(used)!=list(range(488)):
        raise ValueError('incomplete partition')
    def node(i,j):
        if j==i+1:
            return f'v{i:03d}'
        k=(i+j)//2
        return f'(combine\n    {node(i,k)}\n    {node(k,j)} {hex(rows[spans[k][0]][0])})'
    head=''.join('import '+n+'\n'for n in imports)
    body=f'\nnamespace {t.NS}\n\n{t.OPT}\ntheorem complete : verify false false .plain index index=true :=\n  {node(0,488)}\n\nend {t.NS}\n'
    yield 'BasinChannelGate90',head+body
    yield 'BasinChannelLower', '''import BasinChannelGate90
import BasinChannelReport

/-!
# The lower-sign branch of the one-hit, width-nine obstruction

These statements cover only q=false. They do not supply the other
sign or assert a universal lower bound for axial separations.
-/
namespace LangtonsAnt.Basin.Cape.Channel

theorem lower_plain : Closed false .plain :=
  ⟨false,T90.index,T90.initial_ok,T90.complete⟩

theorem lower_checked : Checked false := .inl lower_plain

theorem lower_rebound : Rebound false := lower_checked.rebound

theorem lower_excludes_records : NoRecords false := lower_rebound.no_records

end LangtonsAnt.Basin.Cape.Channel
'''
    yield 'AuditBasinChannelLower','import BasinChannelLower\n\n'+''.join(
        '#print axioms '+name+'\n'for name in targets())

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output',type=Path)
    ap.add_argument('--direct',action='store_true')
    args=ap.parse_args()
    for name,src in files():
        save(name,src,args.output)
if __name__=='__main__':main()
