"""Partition a double-record check by prefixes of genuine unknown reads.

The simulation chooses *only* the sizes of the subtrees. Lean verifies each
leaf afresh with `decide +kernel`, then assembles them with `split_check`.
"""
from collections import Counter
from pathlib import Path


def partition(cap):
    v, log, count = {}, {}, Counter()

    def explore(f, x, y, e, seen, code):
        count[code] += 1
        if x >= 2 or x+f < 2 or f+2 < abs(y):
            return
        if not seen and x < 1 and 2*(x+f) < cap+2:
            return

        def probe(q, i, j, heading):
            count[code] += 1
            if i >= 2:
                if abs(j) > 2:
                    return True
                return any(v.get((2+u,j+w),0) != c
                           for (u,w), c in log.items() if u >= -2)
            if i+q < 2 or q+2 < abs(j):
                return True
            if i < 0:
                if i+q > 12:
                    return False
                for h in range(-14,15,2):
                    t = max(-i,abs(h-j))
                    if q >= t+2 and q+2 >= t+abs(h) and not probe(q-t,0,h,1):
                        return False
                return True
            c = v.get((i,j),0)
            north = c == heading
            z = j + (1 if north else -1)
            d = v.get((i,z),0)
            v[i,j],v[i,z] = 1-c,1-d
            r = north != d
            result = probe(q-1,i + (1 if r else -1),z,r)
            v[i,j],v[i,z] = c,d
            return result

        if x < 0 and x+f <= 12 and probe(f,x,y,e):
            return
        a = v.get((x,y),0 if x >= 0 else None)
        for c in (0,1) if a is None else (a,):
            if a is None:
                log[x,y] = c
            v[x,y] = 1-c
            north = c == e
            z = y + (1 if north else -1)
            b = v.get((x,z),0 if x >= 0 else None)
            for d in (0,1) if b is None else (b,):
                if b is None:
                    log[x,z] = d
                r = north != d
                v[x,z] = 1-d
                explore(f-1,x + (1 if r else -1),z,r,seen or x == 1,
                        code + (str(c) if a is None else '') + (str(d) if b is None else ''))
            if b is None:
                del v[x,z],log[x,z]
            else:
                v[x,z] = b
        if a is None:
            del v[x,y],log[x,y]
        else:
            v[x,y] = a

    explore(cap,0,0,True,False,'')
    sizes = Counter()
    for path,n in count.items():
        for i in range(len(path)+1):
            sizes[path[:i]] += n
    return sizes,count


def main():
    cap = 26
    code = ['import DoubleRecordSearch', 'namespace LangtonsAnt.FrontClock.Double',
            'set_option maxRecDepth 4096\nset_option maxHeartbeats 8000000\nset_option Elab.async false']
    size,count = partition(cap)
    leaves = []

    def segment(path):
        suffix = '_' + path if path else ''
        name = f'wide{suffix}'
        bits = '[' + ','.join('true' if b == '1' else 'false' for b in path) + ']'
        stmt = f'theorem {name} : check {cap} {cap} {bits} fresh [] 0 0 true false = true :=\n  '
        if size[path] > 550 and size[path] > count[path]:
            l, r = segment(path+'0'), segment(path+'1')
            stmt += f'split_check {l} {r}'
        else:
            leaves.append(size[path])
            stmt += 'by decide +kernel'
        code.append(('private ' if suffix else '') + stmt)
        return name

    segment('')
    print(cap,size[''],len(leaves),max(leaves))
    code.append('end LangtonsAnt.FrontClock.Double')
    Path(__file__).with_name('DoubleRecordWideCertificate.lean').write_text('\n\n'.join(code)+'\n')


if __name__ == '__main__':
    main()
