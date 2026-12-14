#!/usr/bin/env python3
"""Recreate the untrusted chart and the kernel-checking partition trees.

Run after building TriadScan. The interpreter only determines how the
kernel work is divided; all numerical checks are reduced by the kernel.
"""
import argparse
from collections import defaultdict
from functools import cache
from pathlib import Path
import subprocess
import tempfile


FIND = """import TriadScan

open LangtonsAnt.RankPorts.Packed
open LangtonsAnt.RankPorts.Triad

def q : Query := ⟨fun _ => [],true⟩

def report (d : Nat) (m : Mark) (x : Shape) : IO Unit :=
  IO.println s!"{key d m.e m.o x} {m.total} {x.i} {x.j} {x.k} {x.u} {x.v} {x.z}"

def collect : Nat → Cursor → IO Unit
  | 0, _ => throw (IO.userError "Target survived unexpectedly")
  | n+1, c => do
    let d := c.d+1
    for z in q.options c do
      let m := c.mark true z.1.length z.2.1.length z.2.2.length
      if m.total ≤ cutoff d then
        report d m m.sig
        report d m (rotate .blue m.sig)
        report d m (rotate .gold m.sig)
      if m.total < lower d || m.later d then
        let mat := matrix z
        if consistent mat then
          if m.total < lower d then throw (IO.userError s!"Minimum at {d} was unsound")
          collect n (q.advance c z mat)

def main : IO Unit := collect 7 start
"""


def chart_text(lines):
    best = {}
    for line in lines.splitlines():
        k, cost, *fields = map(int, line.split())
        row = (k, tuple(fields))
        best[row] = min(cost, best.get(row, cost))
    by_key = defaultdict(list)
    for (k, fields), cost in sorted(best.items()):
        sig = "⟨" + ",".join(map(str,fields)) + "⟩"
        by_key[k].append(f"({cost},{sig})")

    def tree(entries, leaf):
        if len(entries) == 1:
            return leaf(entries[0])
        p = len(entries)//2
        left, right = tree(entries[:p],leaf), tree(entries[p:],leaf)
        return f"if k < {entries[p][0]} then ({left}) else ({right})"

    def leaf(entry):
        k, rows = entry
        return f"if k == {k} then [" + ",".join(rows) + "] else []"

    out = ['import TriadScan','',
           '/-! Generated suggestions only. Coverage is proved by the upper scan. -/',
           'namespace LangtonsAnt.RankPorts.Triad','']
    table = sorted(by_key.items())
    blocks = []
    for p in range(0,len(table),24):
        name = f"block{p//24}"
        blocks.append((table[p][0],name))
        out.extend([f'private def {name} (k : Nat) : List (Nat × Shape) :=',
                    '  ' + tree(table[p:p+24],leaf),''])
    out.extend(['def chart : Chart := fun k =>',
                '  '+tree(blocks, lambda b: b[1]+' k'),'',
                'end LangtonsAnt.RankPorts.Triad',''])
    print(f'{len(best)} signatures, {len(by_key)} keys')
    return '\n'.join(out)


TRAVERSE = """
open LangtonsAnt.RankPorts.Packed
open LangtonsAnt.RankPorts.Triad
set_option maxRecDepth 4096
def strNat (l : List Nat) : String := String.intercalate "," (l.map toString)
def costs (q : Query) (is : List Nat) : Nat → Cursor → IO Unit
| 0, _ => throw <| IO.userError s!"unexpected survivor at {strNat is}"
| n+1, c => do
  let opts := q.options c
  let mut sz := []
  for (z,i) in opts.zipIdx do
    let m := matrix z
    sz := m.length :: sz
    if consistent m then
      if !(q.accept c z) then throw (IO.userError s!"bad goal at {strNat is}, {i}")
      costs q (is ++ [i]) n (q.advance c z m)
  IO.println s!"T {strNat is};{strNat sz.reverse}"

def main : IO Unit := do
  costs ⟨chart,true⟩ [0] 7 start
"""


def run(command, source):
    with tempfile.TemporaryDirectory() as work:
        f = Path(work)/'Walk.lean'
        f.write_text(source, encoding='utf-8')
        result = subprocess.run(command+['-j1','-DwarningAsError=true','--run',str(f)],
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


HEADER = 'namespace LangtonsAnt.RankPorts.Triad\nopen Packed\n'
PRAGMAS = '''set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t
'''
END = 'end LangtonsAnt.RankPorts.Triad\n'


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
                name = 'TriadJob%03d' % len(names)
                names.append((name,n,key[0]))
                body = walker(i,j,e,small,False)
                outputs[name+'.lean'] = ('import TriadWork\n\n'+HEADER+PRAGMAS+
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

    sides = ['top']
    proofs = [diverge((i,),s+'Work',True) for i,s in enumerate(sides)]
    content = ''.join(f'import {n}\n' for n,_,_ in names)+'\n'+HEADER+PRAGMAS+'\n'
    for side,proof in zip(sides,proofs):
        content += f'theorem {side}_checked : {side}Work.good :=\n  {proof}\n\n'
    outputs['TriadTop.lean'] = content+END
    outputs['order_top.txt'] = ''.join(f'{n} {area} {tag}\n' for n,area,tag in names)
    print(f'{len(tree)} prefixes, {sum(map(len,tree.values()))} matrix checks, {len(names)} jobs')
    return outputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--direct',action='store_true',
                        help='invoke lean directly using the caller’s LEAN_PATH')
    parser.add_argument('--output',type=Path,
                        help='write sources here, or compare to current directory if omitted')
    parser.add_argument('--small',type=int,default=2800)
    parser.add_argument('--large',type=int,default=115000)
    args=parser.parse_args()
    if args.small<1000 or args.large<args.small:
        parser.error('use 1000 ≤ small ≤ large')
    command=['lean'] if args.direct else ['lake','env','lean']
    codes=chart_text(run(command,FIND))
    tree=collect(run(command,codes+TRAVERSE))
    outputs=generate(tree,args.small,args.large)
    outputs['TriadCodes.lean']=codes
    for filename,source in sorted(outputs.items()):
        if args.output:
            args.output.mkdir(exist_ok=True,parents=True)
            (args.output/filename).write_text(source,encoding='utf-8')
        elif Path(filename).read_text(encoding='utf-8') != source:
            raise SystemExit('mismatch: '+filename)
    print('All partitions OK')


if __name__ == '__main__':
    main()
