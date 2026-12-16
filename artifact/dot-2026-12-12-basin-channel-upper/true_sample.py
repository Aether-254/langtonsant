#!/usr/bin/env python3
"""Reproduce the first upper-sign verification cluster without changing the pilot."""
import true_plain as t
from pathlib import Path
import argparse
def table():
    rows=t.census()
    spans=t.block([r[-1]for r in rows])
    costs=[sum(r[-1] for r in rows[i:j])for i,j in spans]
    if not(len(spans)==283 and spans[43]==(150,151)and costs[43]==210):
        raise ValueError('pilot mismatch')
    return rows,spans,costs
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
def sample(costs):
    grp,cost=next(groups((i for i in range(len(costs))if i!=43),costs,900,12))
    if len(grp)<5 or cost>900:
        raise ValueError('sample too small or exceeds allowed number of moves')
    return grp,cost
def claims(group):
    header=f'import BasinChannelData91\n\nnamespace {t.NS}\n\n{t.OPT}\n'
    body=''.join(f'theorem v{k:03d} : verify true false .plain index s{k:03d}=true := by decide +kernel\n'for k in group)
    return header+body+f'\nend {t.NS}\n'
def save(name,src,out=None):
    f=Path(name+'.lean')
    if out:
        out.mkdir(parents=True,exist_ok=True)
        (out/f).write_text(src,encoding='utf-8')
    elif f.read_text(encoding='utf-8')!=src:
        raise SystemExit('changed '+name)
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output',type=Path)
    ap.add_argument('--direct',action='store_true')
    args=ap.parse_args()
    rows,spans,costs=table()
    grp,cost=sample(costs)
    print('sample',grp, 'moves',cost,'rows',sum(spans[i][1]-spans[i][0]for i in grp))
    save('BasinChannelSample91',claims(grp),args.output)
