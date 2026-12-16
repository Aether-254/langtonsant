#!/usr/bin/env python3
"""Deterministic upper Channel proofs; checked by Lean, not by this generator."""
from pathlib import Path
import argparse
import true_plain as t
import true_sample as c
NS=t.NS[:-4]
def pieces():
    rows,spans,costs=c.table()
    used,_=c.sample(costs)
    if used!=list(range(11)):
        raise ValueError('sample layout changed')
    rest=[k for k in range(len(costs)) if k not in used and k!=43]
    return rows,spans,list(c.groups(rest,costs,1460,18))
def targets():
    return ([t.NS+'.initial_ok']+[t.NS+f'.v{k:03d}'for k in range(283)]+[t.NS+'.complete']+
            [NS+'.'+n for n in ('upper_plain','upper_checked','upper_rebound','upper_excludes_records')])
def files():
    rows,spans,groups=pieces()
    imports=['BasinChannelPilot91','BasinChannelSample91']
    used=[43]+list(range(11))
    for u,(grp,cost) in enumerate(groups):
        name=f'BasinChannelPack91_{u:02d}'
        imports.append(name)
        used.extend(grp)
        print(name,len(grp),'slices',cost,'moves')
        yield name,c.claims(grp)
    if sorted(used)!=list(range(283)):
        raise ValueError('incomplete partition')
    def node(i,j):
        if j==i+1:
            return f'v{i:03d}'
        k=(i+j)//2
        return f'(combine\n    {node(i,k)}\n    {node(k,j)} {hex(rows[spans[k][0]][0])})'
    head=''.join('import '+n+'\n'for n in imports)
    body=f'\nnamespace {t.NS}\n\n{t.OPT}\ntheorem complete : verify true false .plain index index=true :=\n  {node(0,283)}\n\nend {t.NS}\n'
    yield 'BasinChannelGate91',head+body
    yield 'BasinChannelUpper', '''import BasinChannelGate91
import BasinChannelReport

/-!
# The upper-sign branch of the one-hit, width-nine obstruction

These statements cover only q=true. They do not supply the other
sign or assert a universal lower bound for axial separations.
-/
namespace LangtonsAnt.Basin.Cape.Channel

theorem upper_plain : Closed true .plain :=
  ⟨false,T91.index,T91.initial_ok,T91.complete⟩

theorem upper_checked : Checked true := .inl upper_plain

theorem upper_rebound : Rebound true := upper_checked.rebound

theorem upper_excludes_records : NoRecords true := upper_rebound.no_records

end LangtonsAnt.Basin.Cape.Channel
'''
    yield 'AuditBasinChannelUpper','import BasinChannelUpper\n\n'+''.join(
        '#print axioms '+name+'\n'for name in targets())

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output',type=Path)
    ap.add_argument('--direct',action='store_true')
    args=ap.parse_args()
    for name,src in files():
        c.save(name,src,args.output)
if __name__=='__main__':main()
