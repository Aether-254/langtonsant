"""Generate kernel-checked proofs for deeper streamed rail searches.

The search and sharding heuristic are untrusted. Each shard exports a
theorem about its actual branch/descend path; importing an incorrect
shard cannot establish a different path's conclusion by fiat.
"""
from pathlib import Path
from gen_axial_top_stream import Search
from gen_axial_rails import render


def generate(bottom, height, budget, name):
    module = 'AxialRail' + name[0].upper() + name[1:]
    start = f'start {str(bottom).lower()} root {height} {budget}'
    tree = Search(bottom).choose(([], [], []), height, budget, 1, [])
    print(name, 'nodes', tree.cost, 'cycles', tree.leaf)
    parts = []
    supplied = {}
    ops = ('branch false', 'branch true')

    def moves(z):
        if z.kind == 'step':
            return ('descend',)
        assert z.kind == 'fork'
        return ops

    def seal(z, job, final=False):
        suffix = '' if final else f'Part{len(parts):03}'
        target, filename = name + suffix, module + suffix
        imports, lines = [], []
        checked = chunks = jobs = 0

        def walk(t, work):
            nonlocal checked, chunks, jobs
            if t in supplied:
                source, known = supplied[t]
                imports.append(source)
                return known
            w, p = f'rj{jobs}', f'rp{jobs}'
            jobs += 1
            lines.append(f'private def {w} : Work := {work}')
            if t.cost <= 160:
                checked += t.cost
                chunks += 1
                proof = f'verified {w} {render(t)} (by decide +kernel)'
            else:
                args = [walk(c, op + ' ' + w) for op, c in zip(moves(t), t.kids)]
                proof = f'closed_{t.kind} (s:={w}) ' + ' '.join(args)
            lines.append(f'private theorem {p} : Closed {w} := {proof}')
            return p

        witness = walk(z, job)
        header = [f'import {s}' for s in imports or ['AxialRailStreaming']]
        header.extend(['', 'namespace LangtonsAnt.AxialRails.Search.Stream', '',
                       'set_option maxRecDepth 8192',
                       'set_option maxHeartbeats 8000000',
                       'set_option Elab.async false', ''])
        lines.extend(['', f'theorem {target} : Closed ({job}) := {witness}', '',
                      'end LangtonsAnt.AxialRails.Search.Stream', ''])
        Path(filename + '.lean').write_text('\n'.join(header + lines))
        print(filename, 'reductions', chunks, 'reduced', checked,
              'joins', jobs-chunks, 'imports', len(imports))
        parts.append((filename, target, checked + jobs - chunks))
        supplied[z] = filename, target

    def split(t, job):
        # Count each node once. Sealed subtrees are linked by theorem
        # application in their parent, not recomputed by reduction.
        if t.cost <= 160:
            return t.cost
        sizes, paths = [], []
        for op, c in zip(moves(t), t.kids):
            subjob = f'{op} ({job})'
            paths.append(subjob)
            sizes.append(split(c, subjob))
        if sum(sizes) + 1 > 8200:
            winner = sizes.index(max(sizes))
            seal(t.kids[winner], paths[winner])
            sizes[winner] = 0
        return sum(sizes) + 1

    split(tree, start)
    seal(tree, start, True)
    assert sum(n for _, _, n in parts) == tree.cost
    Path(module + '.txt').write_text(''.join(f + '\n' for f, _, _ in parts))
