#!/usr/bin/env python3
"""Recreate and compare the four partitions of the bounded-period exclusions.

Run after building RankedSight. Every generated leaf is checked by Lean.
"""
import argparse
from functools import cache
from pathlib import Path
import subprocess
import tempfile


TRAVERSE = """open LangtonsAnt.RankPorts Packed WideSight
set_option maxRecDepth 4096
def strNat (l : List Nat) : String := String.intercalate "," (l.map toString)
def costs (q : Query) (is : List Nat) : Nat → Cursor → IO Unit
| 0, _ => throw <| IO.userError "unexpected survivor"
| n+1, c => do
  let opts := q.options c
  let mut sz := []
  for (z,i) in opts.zipIdx do
    let m := Bulk.close (raw (two z.1 z.2))
    sz := m.length :: sz
    if consistent m then
      let b := q.advance c z m
      if q.cheap && !marked atlas q.side b.depth b.even b.oddCost (shape b.front) then
        throw <| IO.userError "missing signature"
      costs q (is ++ [i]) n b
  IO.println s!"T {strNat is};{strNat sz.reverse}"

def query (s cheap : Bool) : Query := ⟨s,cheap⟩

def main : IO Unit := do
  costs (query true true) [0] 7 start
  costs (query false true) [1] 7 start
  costs (query true false) [2] 13 start
  costs (query false false) [3] 13 start

"""


def collect(command, header, entry, tree):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / 'Traverse.lean'
        path.write_text(header + TRAVERSE + entry, encoding='utf-8')
        result = subprocess.run(command + ['-j1', '--run', str(path)],
                                check=True, text=True, stdout=subprocess.PIPE)
        for line in result.stdout.splitlines():
            if line.startswith('T '):
                key, sizes = line[2:].split(';')
                tree[tuple(map(int, key.split(',')))] = [
                    int(x)**2 + 40 for x in sizes.split(',') if x]



ROOTS = [
    ('true', 'true', 6), ('false', 'true', 6),
    ('true', 'false', 12), ('false', 'false', 12),
]
HEADER = 'namespace LangtonsAnt.RankPorts.WideSight\nopen Packed\n'
PRAGMAS = '''set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t
'''

def generate(tree, out, path_out, small, large):
    out.mkdir(parents=True, exist_ok=True)
    defs = ['import WideWork', '', HEADER]
    for i,(side,cheap,fuel) in enumerate(ROOTS):
        defs += [f'def r{i} : Work := Work.root ⟨{side},{cheap}⟩ {fuel}']
    defs += ['end LangtonsAnt.RankPorts.WideSight', '']
    (out/'WideRoots.lean').write_text('\n'.join(defs))
    names = []

    @cache
    def mass(key):
        if key not in tree:
            return 0
        return 90 + sum(cost+mass(key+(i,)) for i,cost in enumerate(tree[key]))

    def diverge(key, expr, external):
        # Parentheses make each fixed root/cut expression a definitionally exact
        # view of the corresponding branch in Work.join and Work.dive.
        def walker(i,j,e,t,ext):
            n=sum(tree[key][k]+mass(key+(k,)) for k in range(i,j))
            if n <= t or i == j:
                if not ext:
                    return 'l'
                name = 'WideJob%03d' % len(names)
                names.append((name,n,key[0]))
                body=walker(i,j,e,small,False)
                (out/(name+'.lean')).write_text('import WideRoots\n\n'+HEADER+PRAGMAS+
                    f'\ntheorem {name} : ({e}).good :=\n  {body}\n\n'+
                    'end LangtonsAnt.RankPorts.WideSight\n')
                return name
            if j==i+1:
                if key+(i,) not in tree:
                    return walker(i,j,e,n,ext)
                return '(d '+diverge(key+(i,),f'({e}).step',ext)+')'
            k=(i+j)//2
            a=walker(i,k,f'({e}).take {k-i}',t,ext)
            b=walker(k,j,f'({e}).drop {k-i}',t,ext)
            return f'(b {k-i} {a} {b})'
        return walker(0,len(tree[key]),expr,large if external else small,external)

    proofs=[diverge((i,),f'r{i}',True) for i in range(4)]
    content=''.join(f'import {n}\n' for n,_,_ in names)+'\n'+HEADER+PRAGMAS+'\n'
    for i,body in enumerate(proofs):
        content+=f'theorem root_good{i} : r{i}.good :=\n  {body}\n\n'
    content+='end LangtonsAnt.RankPorts.WideSight\n'
    (out/'WideAllJobs.lean').write_text(content)
    path_out.write_text(''.join(f'{n} {cost} {tag}\n' for n,cost,tag in names))
    print(f'{len(tree)} prefixes, {sum(map(len,tree.values()))} matrix checks, {len(names)} jobs')

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=Path('jobs'))
    parser.add_argument('--small', type=int, default=2300)
    parser.add_argument('--large', type=int, default=135000)
    args=parser.parse_args()
    data={}
    collect(['lean'], 'import WideSight\n', '', data)
    generate(data,args.output,args.output/'order.txt',args.small,args.large)

if __name__ == '__main__':
    main()
