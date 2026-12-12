"""Partition the symbolic check by prefixes of genuinely unknown reads.
No transition is precomputed or trusted by Lean. The shape of the subdivision
only bounds per-declaration memory; its correctness follows from split_check.
"""
from collections import Counter
from pathlib import Path


def sizes(src):
    v = {(-1,-1):0,(-1,0):1,(-1,1):0,(-2,0):1} if src else {}
    if src == 8:
        v.update({(-2,0):0,(-1,2):0})
    count = Counter()

    def walk(f, x, y, e, code):
        count[code] += 1
        if f == 0 or x > 0 or x + f <= 1:
            return
        first = v.get((x,y), 0 if x >= 0 else None)
        for c in (0,1) if first is None else (first,):
            v[x,y] = 1 - c
            north = (c == e)
            z = y + (1 if north else -1)
            second = v.get((x,z), 0 if x >= 0 else None)
            for d in (0,1) if second is None else (second,):
                r = north != d
                v[x,z] = 1 - d
                walk(f-1, x + (1 if r else -1), z, r,
                     code + (str(c) if first is None else '') + (str(d) if second is None else ''))
            if second is None or (x >= 0 and not second):
                del v[x,z]
            else:
                v[x,z] = second
        if first is None or (x >= 0 and not first):
            del v[x,y]
        else:
            v[x,y] = first
    walk(src+8,0,0,1,'')
    sizes = Counter()
    for k,n in count.items():
        for i in range(len(k)+1):
            sizes[k[:i]] += n
    return sizes


def main():
    code = ['import FrontClockSearch', 'namespace LangtonsAnt.FrontClock',
            'set_option maxRecDepth 4096\nset_option maxHeartbeats 8000000\nset_option Elab.async false']
    for src, view in [(0,'fresh'),(5,'five'),(8,'eight')]:
        size = sizes(src)
        leaves = []

        def segment(path):
            suffix = '_' + path if path else ''
            name = f'safe_{view}{suffix}'
            bits = '[' + ','.join('true' if b == '1' else 'false' for b in path) + ']'
            stmt = f'theorem {name} : check {8+src} {bits} {view} 0 0 true = true :=\n  '
            if size[path] > 650:
                l, r = segment(path+'0'), segment(path+'1')
                stmt += f'split_check {l} {r}'
            else:
                leaves.append(size[path])
                stmt += 'by decide +kernel'
            code.append(('private ' if suffix else '') + stmt)
            return name

        segment('')
        print(view, size[''], len(leaves), max(leaves))

    code.append('end LangtonsAnt.FrontClock')
    Path(__file__).with_name('FrontClockCertificate.lean').write_text('\n\n'.join(code)+'\n')


if __name__ == '__main__':
    main()
