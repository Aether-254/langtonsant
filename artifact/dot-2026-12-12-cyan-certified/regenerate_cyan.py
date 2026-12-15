#!/usr/bin/env python3
"""Reproduce the 148-tick gated upper and lower wall partitions using the Lean interpreter."""
from functools import cache
from pathlib import Path
import argparse
import subprocess
import tempfile

def run(command, source):
    with tempfile.TemporaryDirectory() as work:
        f = Path(work)/'Walk.lean'
        f.write_text(source, encoding='utf-8')
        result = subprocess.run(command+['-j1','-M1470','-DwarningAsError=true','--run',str(f)],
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


TRAVERSE = """import CyanSchedule

open LangtonsAnt.RankPorts
open LangtonsAnt.RankPorts.Packed
open LangtonsAnt.RankPorts.TwinWall.Cyan
set_option maxRecDepth 4096
def strNat (l : List Nat) : String := String.intercalate "," (l.map toString)
def costs (q : ChartWork.Spec) (is : List Nat) : Nat → Cursor → IO Unit
| 0, _ => throw <| IO.userError s!"unexpected survivor at {strNat is}"
| n+1, c => do
  let opts := q.options c
  let mut sz := []
  for (z,i) in opts.zipIdx do
    sz := (z.1.length + z.2.length) :: sz
    match q.jump c z with
    | some child =>
      unless q.admit child do
        throw <| IO.userError s!"admission failed at {strNat (is++[i])}, depth {child.depth}"
      costs q (is ++ [i]) n child
    | none => pure ()
  IO.println s!"T {strNat is};{strNat sz.reverse}"

def main : IO Unit := do
  costs (upper 34).spec [0] (upper 34).depth start
  costs six.spec [1] six.depth start
  costs seven.spec [2] seven.depth start
"""

HEADER = 'namespace LangtonsAnt.RankPorts.TwinWall.Cyan\nopen ChartWork\n'
PRAGMAS = '''set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t
'''
END = 'end LangtonsAnt.RankPorts.TwinWall.Cyan\n'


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
            # A terminal singleton cannot be subdivided further, even if
            # it exceeds one of the replay-size hints above.
            terminal = j == i+1 and key+(i,) not in tree
            if n <= t or i == j or terminal:
                if not ext:
                    return 'l'
                name = 'CyanJob%03d' % len(names)
                names.append((name,n,key[0]))
                body = walker(i,j,e,small,False)
                outputs[name+'.lean'] = ('import CyanSchedule\n\n'+HEADER+PRAGMAS+
                    f'\ntheorem {name} : ({e}).good :=\n  {body}\n\n'+END)
                return name
            if j == i+1:
                return '(d '+diverge(key+(i,),f'({e}).step',ext)+')'
            k=(i+j)//2
            lhs=walker(i,k,f'({e}).take {k-i}',t,ext)
            rhs=walker(k,j,f'({e}).drop {k-i}',t,ext)
            return f'(b {k-i} {lhs} {rhs})'
        return walker(0,len(tree[key]),expr,large if external else small,external)

    upper = diverge((0,), '(upper 34).work', True)
    lower = diverge((1,), 'six.work', True)
    other = diverge((2,), 'seven.work', True)
    # Pack consecutive claims from the same sweep into replay modules.
    groups = []
    forced = set()
    for index, triple in enumerate(names):
        name,area,tag = triple
        if (index == 0 or groups[-1][0][2] != tag or index in forced or len(groups[-1]) >= 8 or
                area+sum(a for _,a,_ in groups[-1]) > 72000):
            groups.append([])
        groups[-1].append(triple)
    modules = []
    for group in groups:
        if len(group)==1:
            modules.append(group[0])
            continue
        file=group[0][0].replace('Job','Batch')
        header='import CyanSchedule\n\n'+HEADER+PRAGMAS
        claims=''
        for name,_,_ in group:
            block=outputs.pop(name+'.lean')
            assert block.startswith(header) and block.endswith(END)
            claims+=block[len(header):-len(END)]
        outputs[file+'.lean']=header+claims+END
        modules.append((file,sum(a for _,a,_ in group),group[0][2]))
    imports = ''.join(f'import {n}\n' for n,_,_ in modules)
    content = imports+'\n'+HEADER+PRAGMAS+'\n'
    content += f'theorem upper_checked : (upper 34).work.good :=\n  {upper}\n\n'
    content += f'theorem six_checked : six.work.good :=\n  {lower}\n\n'
    content += f'theorem seven_checked : seven.work.good :=\n  {other}\n\n'
    outputs['CyanChecked.lean'] = content+END
    outputs['order_cyan.txt'] = ''.join(f'{n} {area} {tag}\n' for n,area,tag in modules)
    print(f'{len(tree)} prefixes, {sum(map(len,tree.values()))} matrix checks, {len(names)} claims in {len(modules)} modules')
    return outputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--direct',action='store_true',
                        help='invoke lean directly using the caller’s LEAN_PATH')
    parser.add_argument('--output',type=Path,
                        help='write sources here, or compare to current directory if omitted')
    parser.add_argument('--small',type=int,default=1500)
    parser.add_argument('--large',type=int,default=18000)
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
