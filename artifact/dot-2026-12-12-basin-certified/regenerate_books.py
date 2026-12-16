#!/usr/bin/env python3
"""Generate, or compare, the two fixed banks for Basin.Ribbon.Valid."""
import argparse
from collections import deque
from pathlib import Path

DIRECTIONS = [(1,0),(0,-1),(-1,0),(0,1)]


def trace(a):
    """Breadth-first enumeration, by launched height in increasing order."""
    q = deque([(frozenset(),0)])
    seen = set(q)
    rows = []
    work = []
    while q:
        mask, marks = q.popleft()
        rows.append((sum(1<<(9*(y+3)+x) for x,y in mask),marks))
        steps = 0
        for h in range(a,6,2):
            z = set(mask)
            u = marks
            x,y,d = 0,h,0
            for i in range(140):
                if u==255 or (x==0 and not 0<=y<=5):
                    break
                if x<0:
                    node = frozenset(z),u
                    if node not in seen:
                        q.append(node)
                        seen.add(node)
                    break
                if not (0<=x<9 and -3<=y<=8):
                    raise ValueError(f'out of room: {(a,x,y)}')
                if x==1 and 0<=y+1-a<8:
                    u |= 1<<(y+1-a)
                white = (x,y) not in z
                z ^= {(x,y)}
                d = (d+(1 if white else -1))%4
                x += DIRECTIONS[d][0]
                y += DIRECTIONS[d][1]
                steps += 1
            else:
                raise ValueError(f'fuel exhausted in bank {a}')
        work.append(steps)
    return rows,work


def slices(a,work):
    """The zero-bank segment [78,94) retains the tested pilot cuts."""
    def pack(x,y):
        result = []
        for i in range(x,y):
            if not result or i-result[-1]>=8 or sum(work[result[-1]:i+1])>132:
                result.append(i)
        return result
    if a == 0:
        return pack(0,78)+[78,80,81,82,86,87,91,92]+pack(94,len(work))+[len(work)]
    return pack(0,len(work))+[len(work)]


def make(a):
    rows,work = trace(a)
    cuts = slices(a,work)
    print(f'Bank {a}: {len(rows)} rows, {len(cuts)-1} slices, '
          f'{sum(work)} moves, max slice {max(sum(work[x:y]) for x,y in zip(cuts,cuts[1:]))}')
    literals = ',\n'.join(f'  ({hex(b)},{hex(u)})' for b,u in rows)
    src = f"""import BasinChunks

/-! A proposed table; the closed computation checks every transition. -/
namespace LangtonsAnt.Basin.Ribbon

def book{a} : Bank := [
{literals}]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

"""
    def label(i):
        return f'tested{a}_{i:03d}'
    for i,j in zip(cuts,cuts[1:]):
        src += f'theorem {label(i)} : covers book{a} {a} {i} {j-i}=true := by decide +kernel\n'

    def combine(l,r,indent):
        if r==l+1:
            return label(cuts[l])
        mid = (l+r)//2
        gap = '\n'+' '*(indent+2)
        lhs = combine(l,mid,indent+2)
        rhs = combine(mid,r,indent+2)
        return (f'(join (j:={cuts[mid]-cuts[l]}) (k:={cuts[r]-cuts[mid]})'
                f'{gap}{lhs}{gap}{rhs})')

    return src+f"""
theorem approved{a} : Valid book{a} {a}=true :=
  complete (k:={len(rows)}) (by decide) (by decide)
    {combine(0,len(cuts)-1,4)}

end LangtonsAnt.Basin.Ribbon
"""


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--direct',action='store_true',help='compare files in this directory (default)')
    ap.add_argument('--output',type=Path,help='write fresh sources to this directory')
    args = ap.parse_args()
    for a in (0,1):
        name = f'BasinBook{a}.lean'
        text = make(a)
        if args.output:
            args.output.mkdir(exist_ok=True,parents=True)
            (args.output/name).write_text(text,encoding='utf-8')
        elif Path(name).read_text(encoding='utf-8')!=text:
            raise SystemExit('mismatch: '+name)
    print('Both banks match' if not args.output else 'Both banks written')


if __name__=='__main__':
    main()
