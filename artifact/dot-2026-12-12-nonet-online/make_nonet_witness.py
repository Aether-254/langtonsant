#!/usr/bin/env python3
"""Partition an exact finite example into small Lean kernel checks."""
from pathlib import Path
import argparse

def render():
    stride,T=70,1775
    x=y=d=count=0
    black=[(2,4)]
    dx=(0,1,0,-1); dy=(1,0,-1,0)
    counts=[0]
    times=[0]
    lines=[
        'import NonetWitness','','namespace LangtonsAnt.FreshPieces.CutSearch',
        'set_option maxHeartbeats 0','set_option maxRecDepth 25000',
        'set_option quotPrecheck false','',
        'def snap0 : FiniteState := exampleSeed',
    ]
    for n in range(1,T+1):
        cell=(x,y)
        if cell in black:
            black.remove(cell); d=(d+3)%4
        else:
            black.insert(0,cell); d=(d+1)%4
        old=x; x+=dx[d]; y+=dy[d]; count+=old<5<=x
        if n%stride==0 or n==T:
            j=len(times)
            coords=', '.join(f'({a},{b})' for a,b in black)
            heading=('north','east','south','west')[d]
            lines += [f'def snap{j} : FiniteState := ⟨[{coords}],({x},{y}),.{heading}⟩']
            times.append(n);counts.append(count)
    assert (x,count)==(32,9)
    lines += ['', 'private theorem seen0 : tally 5 exampleSeed 0=(snap0,0) := rfl','']
    for j in range(1,len(times)):
        t=times[j]; prev=times[j-1]; inc=t-prev
        cnt=counts[j]; delta=cnt-counts[j-1]
        lines.extend([
            f'private theorem block{j} : tally 5 snap{j-1} {inc}=(snap{j},{delta}) := by decide +kernel',
            f'private theorem seen{j} : tally 5 exampleSeed {t}=(snap{j},{cnt}) := by',
            f'  change tally 5 exampleSeed ({prev}+{inc})=(snap{j},{cnt})',
            f'  rw [tally_add,seen{j-1}]',
            f'  change ((tally 5 snap{j-1} {inc}).1,{counts[j-1]}+(tally 5 snap{j-1} {inc}).2)=(snap{j},{cnt})',
            f'  rw [block{j}]',
            '  rfl','',
        ])
    lines += [
        'theorem example_finite_observation :',
        '    (tally 5 exampleSeed 1775).1.pos.1=32 ∧',
        '      (tally 5 exampleSeed 1775).2=9 := by',
        f'  rw [seen{len(times)-1}]',
        '  exact ⟨rfl,rfl⟩','',
        'theorem example_detected : EventuallyStandard exampleSeed.toState :=',
        '  example_detected_of_observation example_finite_observation','',
        '#print axioms example_finite_observation',
        '#print axioms example_detected','',
        'end LangtonsAnt.FreshPieces.CutSearch',''
    ]
    return '\n'.join(lines)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('output',type=Path)
    args=p.parse_args()
    args.output.write_text(render(),encoding='utf-8')
