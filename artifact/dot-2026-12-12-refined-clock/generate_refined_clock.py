"""Partition the symbolic check by prefixes of genuinely unknown reads.
No transition is precomputed or trusted by Lean. The shape of the subdivision
only bounds per-declaration memory; its correctness follows from split_check.
"""
from collections import Counter
from pathlib import Path


def sizes(src, view):
    v = {}
    if src:
        v.update({(-1,-1):0,(-1,0):1})
    if src >= 6:
        v[-1,1] = 0
        if view == 'p6':
            v[-2,0] = 1
        else:
            v[-1,2] = 0
    if src >= 8:
        v[-2,0] = 0
    if src == 10:
        v.update({(-1,i):int(i in (0,-2)) for i in range(-12,13)})
        v.update({(-2,-2):0,(-2,-1):1,(-2,0):0,(-3,-1):0,(-3,-2):0})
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
    walk(src+9,0,0,1,'')
    sizes = Counter()
    for k,n in count.items():
        for i in range(len(k)+1):
            sizes[k[:i]] += n
    return sizes


def main():
    code = ['import RefinedClockSearch', 'namespace LangtonsAnt.FrontClock.Refined',
            'set_option maxRecDepth 4096\nset_option maxHeartbeats 8000000\nset_option Elab.async false']
    for src, view in [(0,'blank'),(2,'p2'),(6,'p6'),(6,'q6'),(8,'p8'),(10,'p10')]:
        size = sizes(src,view)
        init = 'fresh' if not src else f'(seed {view})'
        leaves = []

        def segment(path):
            suffix = '_' + path if path else ''
            name = f'safe_{view}{suffix}'
            bits = '[' + ','.join('true' if b == '1' else 'false' for b in path) + ']'
            stmt = f'theorem {name} : check {9+src} {bits} {init} 0 0 true = true :=\n  '
            if size[path] > (360 if src == 10 else 550):
                l, r = segment(path+'0'), segment(path+'1')
                stmt += f'split_check {l} {r}'
            else:
                leaves.append(size[path])
                stmt += 'by decide +kernel'
            code.append(('private ' if suffix else '') + stmt)
            return name

        segment('')
        print(view, size[''], len(leaves), max(leaves))

    code.append('end LangtonsAnt.FrontClock.Refined')
    Path(__file__).with_name('RefinedClockCertificate.lean').write_text('\n\n'.join(code)+'\n')


if __name__ == '__main__':
    main()
