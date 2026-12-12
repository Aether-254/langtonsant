#!/usr/bin/env python3
"""Rebuild the five small RankedSpan certificate sources.

Run in the Lean source root after building RankedExplore. The generated
atlas is a hint, the proof terms only choose where to split conjunctions.
Every leaf is checked by the Lean kernel when compiling the sources.
"""
import argparse
from collections import defaultdict
from functools import cache
from pathlib import Path
import subprocess
import tempfile


TRAVERSE = """open LangtonsAnt.RankPorts Packed
set_option maxRecDepth 4096
def strNat (l : List Nat) : String := String.intercalate "," (l.map toString)
def costs (q : Scan) (is : List Nat) : Nat → Cursor → IO Unit
| 0, _ => throw <| IO.userError "unexpected survivor"
| n+1, c => do
  if q.cheap then
    let x := shape c.front
    let s := if q.side then "1" else "-1"
    IO.println s!"S {s} {c.depth} {c.even} {c.oddCost} {x.i} {x.j} {x.u} {x.v}"
  let opts := q.options c
  let mut sz := []
  for (z,i) in opts.zipIdx do
    let m := close (raw (two z.1 z.2))
    sz := m.length :: sz
    if consistent m then
      let b := q.advance c z m
      costs q (is ++ [i]) n b
  IO.println s!"T {strNat is};{strNat sz.reverse}"

"""
SUPPORT = """def main : IO Unit := do
  costs (scan true true) [0] 7 start
  costs (scan false true) [1] 7 start
"""
DEEP = """def main : IO Unit := do
  costs (scan true false) [2] 14 start
  costs (scan false false) [3] 14 start
"""


def collect(command, header, entry, tree, signatures):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / 'Traverse.lean'
        path.write_text(header + TRAVERSE + entry, encoding='utf-8')
        result = subprocess.run(command + ['-j1', '--run', str(path)],
                                check=True, text=True, stdout=subprocess.PIPE)
        for line in result.stdout.splitlines():
            if line.startswith('S '):
                signatures.add(line[2:])
            elif line.startswith('T '):
                key, sizes = line[2:].split(';')
                tree[tuple(map(int, key.split(',')))] = [
                    int(x)**2 + 40 for x in sizes.split(',') if x]


def atlas_text(signatures):
    groups = defaultdict(lambda: defaultdict(list))
    for line in sorted(signatures):
        side, depth, even, odd, *shape = map(int, line.split())
        groups[side, depth][22*even+odd].append('⟨'+','.join(map(str, shape))+'⟩')

    def branch(group, keys, indent):
        pad = ' ' * indent
        if len(keys) < 3:
            return ''.join(f"{pad}if k == {key} then [{','.join(group[key])}] else\n"
                           for key in keys) + pad + '[]\n'
        pivot = len(keys)//2
        return (f'{pad}if k < {keys[pivot]} then\n' +
                branch(group, keys[:pivot], indent+2) + pad + 'else\n' +
                branch(group, keys[pivot:], indent+2))

    source = """import RankedExplore

/-!
# Candidate signatures for cheap prefixes

Each lookup key is 22 times the even crossing cost plus the odd cost.
The table is only a list of suggestions; all its required coverage
will be checked by the same verified transition system.
-/

namespace LangtonsAnt.RankPorts

def atlas : Atlas := fun s d e o =>
  let k := e*22+o
  match s, d with
"""
    for side in [1, -1]:
        for depth in range(7):
            g = groups[side, depth]
            source += f'  | {str(side == 1).lower()}, {depth} =>\n'
            source += branch(g, sorted(g), 4)
    return source + """  | _, _ => []

def scan (s cheap : Bool) : Scan := ⟨atlas,s,cheap⟩

end LangtonsAnt.RankPorts
"""


def proof_text(tree, tag, limit):
    @cache
    def mass(key):
        if key not in tree:
            return 0
        return 90 + sum(c + mass(key+(i,)) for i, c in enumerate(tree[key]))

    def emit(key):
        if mass(key) <= limit:
            return 'l'

        def loop(i, j):
            if sum(tree[key][k] + mass(key+(k,)) for k in range(i, j)) <= limit:
                return 'l'
            if j == i+1:
                return '(d '+emit(key+(i,))+')'
            k = (i+j)//2
            return '(b '+str(k-i)+' '+loop(i,k)+' '+loop(k,j)+')'

        return '(n '+loop(0,len(tree[key]))+')'

    name = ['CheapTop','CheapBottom','DeepTop','DeepBottom'][tag]
    proof = emit((tag,))
    return 'Ranked'+name+'.lean', f"""import RankedPartition
import RankedAtlas

/-! Mechanical partition of the conjunction only. The kernel checks
each leaf directly and internal nodes cover both halves. -/
namespace LangtonsAnt.RankPorts
set_option maxHeartbeats 1000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => divide k x y
local notation "d " t:arg => descend (by decide +kernel) t
local notation "n " t:arg => node t

theorem {name[0].lower()+name[1:]} :
    (scan {str(tag%2==0).lower()} {str(tag<2).lower()}).verify {7 if tag<2 else 14} start = true :=
  {proof}

end LangtonsAnt.RankPorts
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--direct', action='store_true',
                        help='invoke lean directly using the caller’s LEAN_PATH')
    parser.add_argument('--output', type=Path,
                        help='write sources here; if omitted, compare to the current directory')
    parser.add_argument('--limit', type=int, default=2300,
                        help='heuristic per-leaf cost, used only to partition the proof')
    args = parser.parse_args()
    if args.limit < 1000:
        parser.error('use a cost limit of at least 1000')
    command = ['lean'] if args.direct else ['lake', 'env', 'lean']
    data = {}
    signatures = set()
    cheap = ('import RankedExplore\nopen LangtonsAnt.RankPorts\n'
             'def scan (s cheap : Bool) : Scan := ⟨fun _ _ _ _ => [], s, cheap⟩\n')
    collect(command, cheap, SUPPORT, data, signatures)
    atlas = atlas_text(signatures)
    collect(command, atlas, DEEP, data, signatures)
    print(f'{len(signatures)} signatures, {len(data)} prefixes, '
          f'{sum(map(len,data.values()))} matrix checks')
    outputs = {'RankedAtlas.lean': atlas}
    outputs.update(proof_text(data, tag, args.limit) for tag in range(4))
    for filename, text in outputs.items():
        if args.output:
            args.output.mkdir(exist_ok=True, parents=True)
            (args.output / filename).write_text(text, encoding='utf-8')
        elif Path(filename).read_text(encoding='utf-8') != text:
            raise SystemExit('mismatch: '+filename)
        print(filename, 'OK')


if __name__ == '__main__':
    main()
