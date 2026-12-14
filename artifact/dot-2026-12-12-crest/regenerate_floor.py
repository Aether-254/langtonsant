#!/usr/bin/env python3
"""Reproduce the simultaneous seven- and eight-cut lower checks."""
from functools import cache
from pathlib import Path
import argparse
from regenerate_triad import run, collect

TRAVERSE = """import VaultFloor

open LangtonsAnt.RankPorts
open LangtonsAnt.RankPorts.Packed
open LangtonsAnt.RankPorts.Vault.Floor
set_option maxRecDepth 4096
def strNat (l : List Nat) : String := String.intercalate "," (l.map toString)
def costs (is : List Nat) : Nat → Triad.Cursor → IO Unit
| 0, _ => throw <| IO.userError s!"unexpected survivor at {strNat is}"
| n+1, c => do
  let opts := options c
  let mut sz := []
  for (z,i) in opts.zipIdx do
    let m := Triad.matrix z
    sz := m.length :: sz
    if consistent m then
      if !(accept c z) then throw (IO.userError s!"bad goal at {strNat is}, {i}")
      costs (is ++ [i]) n (advance c z m)
  IO.println s!"T {strNat is};{strNat sz.reverse}"

def main : IO Unit := costs [0] 8 Triad.start
"""

HEADER = 'namespace LangtonsAnt.RankPorts.Vault.Floor\nopen Packed\n'
PRAGMAS = '''set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t
'''
END = 'end LangtonsAnt.RankPorts.Vault.Floor\n'


def generate(tree, small, large):
    names, outputs = [], {}

    @cache
    def mass(key):
        if key not in tree:
            return 0
        return 90 + sum(c + mass(key+(i,)) for i,c in enumerate(tree[key]))

    def diverge(key, expr, external):
        def walker(i,j,e,t,ext):
            n = sum(tree[key][k]+mass(key+(k,)) for k in range(i,j))
            if n <= t or i == j:
                if not ext:
                    return 'l'
                name = 'FloorJob%03d' % len(names)
                names.append((name,n,key[0]))
                body = walker(i,j,e,small,False)
                outputs[name+'.lean'] = ('import VaultFloor\n\n'+HEADER+PRAGMAS+
                    f'\ntheorem {name} : ({e}).good :=\n  {body}\n\n'+END)
                return name
            if j == i+1:
                if key+(i,) not in tree:
                    return walker(i,j,e,n,ext)
                return '(d '+diverge(key+(i,),f'({e}).step',ext)+')'
            k=(i+j)//2
            lhs=walker(i,k,f'({e}).take {k-i}',t,ext)
            rhs=walker(k,j,f'({e}).drop {k-i}',t,ext)
            return f'(b {k-i} {lhs} {rhs})'
        return walker(0,len(tree[key]),expr,large if external else small,external)

    sides = ['floor']
    proofs = [diverge((i,),s+'Work',True) for i,s in enumerate(sides)]
    content = ''.join(f'import {n}\n' for n,_,_ in names)+'\n'+HEADER+PRAGMAS+'\n'
    for side,proof in zip(sides,proofs):
        content += f'theorem {side}_checked : {side}Work.good :=\n  {proof}\n\n'
    outputs['FloorChecked.lean'] = content+END
    outputs['order_floor.txt'] = ''.join(f'{n} {area} {tag}\n' for n,area,tag in names)
    print(f'{len(tree)} prefixes, {sum(map(len,tree.values()))} matrix checks, {len(names)} jobs')
    return outputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--direct',action='store_true',
                        help='invoke lean directly using the caller’s LEAN_PATH')
    parser.add_argument('--output',type=Path,
                        help='write sources here, or compare to current directory if omitted')
    parser.add_argument('--small',type=int,default=2800)
    parser.add_argument('--large',type=int,default=50000)
    args=parser.parse_args()
    if args.small<1000 or args.large<args.small:
        parser.error('use 1000 ≤ small ≤ large')
    command=['lean'] if args.direct else ['lake','env','lean']
    tree=collect(run(command,TRAVERSE))
    outputs=generate(tree,args.small,args.large)
    for filename,source in sorted(outputs.items()):
        if args.output:
            args.output.mkdir(exist_ok=True,parents=True)
            (args.output/filename).write_text(source,encoding='utf-8')
        elif Path(filename).read_text(encoding='utf-8') != source:
            raise SystemExit('mismatch: '+filename)
    print('All partitions OK')


if __name__ == '__main__':
    main()
