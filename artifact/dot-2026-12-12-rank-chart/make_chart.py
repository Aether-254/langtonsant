#!/usr/bin/env python3
"""Build the literal top-prefix shape chart from a proposed traversal."""
import argparse
from collections import defaultdict
from pathlib import Path

def render(src):
    cells=defaultdict(set)
    for line in src.read_text().splitlines():
        if line.startswith('S '):
            d,e,o,i,j,u,v=map(int,line[2:].split(','))
            assert e<32 and o<32
            cells[d,e,o].add((i,j,u,v))
    s=['import WideChart','','namespace LangtonsAnt.RankPorts.WideChart','',
       'set_option maxRecDepth 20000','set_option maxHeartbeats 0','',
       'private def table (key : Nat) : List Shape := match key with']
    for (d,e,o),values in sorted(cells.items()):
        s.append(f'  | {d*1024+e*32+o} => ['+
            ', '.join('⟨'+','.join(map(str,v))+'⟩' for v in sorted(values))+']')
    s += ['  | _ => []','','def data : Atlas := fun s d e o =>',
          '  if s &&  e < 32 && o < 32 then table (d*1024+e*32+o) else []','',
          'end LangtonsAnt.RankPorts.WideChart']
    return '\n'.join(s)+'\n'

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('trace',type=Path)
    p.add_argument('output',type=Path)
    a=p.parse_args()
    a.output.write_text(render(a.trace),encoding='utf-8')
