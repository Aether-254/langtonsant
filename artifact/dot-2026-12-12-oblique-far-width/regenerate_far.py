#!/usr/bin/env python3
"""Recreate the three resumable kernel-checking partition trees.

Run after building DelayScan. The interpreter only determines how the
kernel work is divided; all numerical checks are reduced by the kernel.
"""
import argparse
from functools import cache
from pathlib import Path
import subprocess
import tempfile


TRAVERSE = """import DelayScan
open LangtonsAnt.RankPorts Packed Delay
set_option maxRecDepth 4096
def strNat (l : List Nat) : String := String.intercalate "," (l.map toString)
def costs (q : Delay.Query) (is : List Nat) : Nat → Delay.Cursor → IO Unit
| 0, _ => throw <| IO.userError s!"unexpected survivor at {strNat is}"
| n+1, c => do
  let opts := q.options n c
  let mut sz := []
  for (a,i) in opts.zipIdx do
    let m := Delay.matrix c a
    sz := m.length :: sz
    if consistent m then
      costs q (is ++ [i]) n (q.next c a m)
  IO.println s!"T {strNat is};{strNat sz.reverse}"

def main : IO Unit := do
  costs ⟨134,true,true,3⟩ [0] 16 (Delay.start 40)
  costs ⟨134,false,true,3⟩ [1] 18 (Delay.start 32)
  costs ⟨134,false,false,3⟩ [2] 18 (Delay.start 36)

"""


def run(command, source):
    with tempfile.TemporaryDirectory() as work:
        f = Path(work)/'Walk.lean'
        f.write_text(source, encoding='utf-8')
        result = subprocess.run(command+['-j1','-M1300','-DwarningAsError=true','--run',str(f)],
                                text=True, stdout=subprocess.PIPE)
        if result.returncode:
            print(result.stdout[-1200:])
            result.check_returncode()
        return result.stdout


def collect(lines):
    tree = {}
    for line in lines.splitlines():
        if line.startswith('T '):
            key, sizes = line[2:].split(';')
            tree[tuple(map(int,key.split(',')))] = [
                int(x)**2 + 40 for x in sizes.split(',') if x]
    return tree


HEADER = 'namespace LangtonsAnt.RankPorts.Far\nopen Packed\n'
PRAGMAS = '''set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t
'''
END = 'end LangtonsAnt.RankPorts.Far\n'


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
                name = 'FarJob%03d' % len(names)
                names.append((name,n,key[0]))
                body = walker(i,j,e,small,False)
                outputs[name+'.lean'] = ('import FarWork\n\n'+HEADER+PRAGMAS+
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

    sides = ['southTop','southBottom','northBottom']
    proofs = [diverge((i,),s+'Work',True) for i,s in enumerate(sides)]
    content = ''.join(f'import {n}\n' for n,_,_ in names)+'\n'+HEADER+PRAGMAS+'\n'
    for side,proof in zip(sides,proofs):
        content += f'theorem {side}_checked : {side}Work.good :=\n  {proof}\n\n'
    outputs['FarAllJobs.lean'] = content+END
    outputs['order_far.txt'] = ''.join(f'{n} {area} {tag}\n' for n,area,tag in names)
    print(f'{len(tree)} prefixes, {sum(map(len,tree.values()))} matrix checks, {len(names)} jobs')
    return outputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--direct',action='store_true',
                        help='invoke lean directly using the caller’s LEAN_PATH')
    parser.add_argument('--output',type=Path,
                        help='write sources here, or compare to current directory if omitted')
    parser.add_argument('--small',type=int,default=2800)
    parser.add_argument('--large',type=int,default=140000)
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
