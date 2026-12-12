"""Partition the symbolic check by prefixes of genuinely unknown reads.
No transition is precomputed or trusted by Lean. The shape of the subdivision
only bounds per-declaration memory; its correctness follows from split_check.
"""
from collections import Counter
from pathlib import Path


def sizes(rate, target):
    v = {}
    count = Counter()

    def walk(f, x, y, e, record, code):
        count[code] += 1
        if record == target or f+x <= record+1 + rate*(target-1-record):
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
                i = x + (1 if r else -1)
                walk(f-1, i, z, r, max(record,i),
                     code + (str(c) if first is None else '') + (str(d) if second is None else ''))
            if second is None or (x >= 0 and not second):
                del v[x,z]
            else:
                v[x,z] = second
        if first is None or (x >= 0 and not first):
            del v[x,y]
        else:
            v[x,y] = first
    walk(rate*target,0,0,1,0,'')
    sizes = Counter()
    for k,n in count.items():
        for i in range(len(k)+1):
            sizes[k[:i]] += n
    return sizes


def main():
    rate, target = 11,5
    code = ['import PrefixClockSearch', 'namespace LangtonsAnt.FrontClock.Prefix',
            'set_option maxRecDepth 4096\nset_option maxHeartbeats 12000000\nset_option Elab.async false']
    size = sizes(rate, target)
    leaves = []

    def segment(path):
        suffix = '_' + path if path else ''
        name = f'safe{suffix}'
        bits = '[' + ','.join('true' if b == '1' else 'false' for b in path) + ']'
        stmt = (f'theorem {name} : check {rate} {rate*target} {bits}'
                f' fresh 0 0 true 0 {target} = true :=\n  ')
        if size[path] > 725:
            left, right = segment(path+'0'), segment(path+'1')
            stmt += f'split_check {left} {right}'
        else:
            leaves.append(size[path])
            stmt += 'by decide +kernel'
        code.append(('private ' if suffix else '') + stmt)
        return name

    segment('')
    print(rate, target, size[''], len(leaves), max(leaves))
    code.append('end LangtonsAnt.FrontClock.Prefix')
    Path(__file__).with_name('PrefixClockCertificate.lean').write_text('\n\n'.join(code)+'\n')


if __name__ == '__main__':
    main()
