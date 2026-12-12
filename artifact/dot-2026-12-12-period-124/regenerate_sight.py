#!/usr/bin/env python3
"""Recreate and compare the four partitions of the bounded-period exclusions.

Run after building RankedSight. Every generated leaf is checked by Lean.
"""
import argparse
from functools import cache
from pathlib import Path
import subprocess
import tempfile


TRAVERSE = """open LangtonsAnt.RankPorts Packed Sight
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

    name = ['SightCheapTop','SightCheapBottom','SightDeepTop','SightDeepBottom'][tag]
    proof = emit((tag,))
    return 'Ranked'+name+'.lean', f"""import RankedSight

/-! Mechanical partition of the conjunction only. The kernel checks
each leaf directly and internal nodes cover both halves. -/
namespace LangtonsAnt.RankPorts.Sight
set_option maxHeartbeats 1000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => divide k x y
local notation "d " t:arg => descend (by decide +kernel) t
local notation "n " t:arg => node t

theorem {name[0].lower()+name[1:]} :
    (Query.mk {str(tag%2==0).lower()} {str(tag<2).lower()}).verify {7 if tag<2 else 13} start = true :=
  {proof}

end LangtonsAnt.RankPorts.Sight
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--direct', action='store_true',
                        help='invoke lean directly using the caller’s LEAN_PATH')
    parser.add_argument('--output', type=Path,
                        help='write sources here; if omitted, compare to the current directory')
    parser.add_argument('--limit', type=int, default=4700,
                        help='heuristic per-leaf cost, used only to partition the proof')
    args = parser.parse_args()
    if args.limit < 1000:
        parser.error('use a cost limit of at least 1000')
    command = ['lean'] if args.direct else ['lake', 'env', 'lean']
    data = {}
    collect(command, 'import RankedSight\n', '', data)
    print(f'{len(data)} prefixes, {sum(map(len,data.values()))} matrix checks')
    outputs = dict(proof_text(data, tag, min(args.limit, 1900) if tag == 3 else args.limit)
                   for tag in range(4))
    for filename, text in outputs.items():
        if args.output:
            args.output.mkdir(exist_ok=True, parents=True)
            (args.output / filename).write_text(text, encoding='utf-8')
        elif Path(filename).read_text(encoding='utf-8') != text:
            raise SystemExit('mismatch: '+filename)
        print(filename, 'OK')


if __name__ == '__main__':
    main()
