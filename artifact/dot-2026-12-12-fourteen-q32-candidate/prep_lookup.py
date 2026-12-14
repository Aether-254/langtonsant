#!/usr/bin/env python3
"""Pack western aperture data from the independent XY replay."""
from pathlib import Path
from struct import unpack
import sys

def read_book(path, high):
    with Path(path).open("rb") as f:
        def get(n):
            return int.from_bytes(f.read(n),"little")
        sets = []
        for _ in range(get(4)):
            n=get(4)
            sets.append(sum(1<<i for i in unpack(f"<{n}H",f.read(n*2))))
        ids={v:i for i,v in enumerate(sets)}
        assert len(ids)==len(sets) and sets[0]==0
        def add(v):
            if v not in ids:
                ids[v]=len(sets)
                sets.append(v)
            return ids[v]
        def values(v):
            while v:
                i=v.bit_length()-1
                yield i
                v ^= 1<<i
        def retained(d,m):
            if d==1:return ((m&3)<<2)|((m&60)<<4)
            if d==2:return (m&3)<<6
            return 0
        def pack(row):
            return sum(x<<(16*j) for j,x in enumerate(row))
        nr=len(sets)
        compressed=[]
        for i in range(nr):
            compressed.append([i]+[add(sum(1<<m for m in {retained(d,b) for b in values(sets[i])})) for d in (1,2,3)])
        red=[pack(x[1:]) for x in compressed]
        np=get(4)
        assert get(4)==0
        panels=[]
        intersections={}
        for _ in range(np):
            lanes=unpack("<14H",f.read(28))
            ext=lanes[1 if high else 7]
            panels.append((ext,)+lanes)
            v=intersections.get(ext)
            if v is None:
                intersections[ext]=[sets[i] for i in lanes]
            else:
                for j,i in enumerate(lanes):v[j]&=sets[i]
        base_id={s:i for i,s in enumerate(sorted(intersections))}
        base=[pack([s]+[add(v) for v in intersections[s]]) for s in base_id]
        panel=[pack(x+(base_id[x[0]],)) for x in panels]
        lookup={}
        move_id={}
        for _ in range(get(4)):
            raw=get(8);dest=get(4)
            sd=raw>>19
            q=(raw>>12)&7
            h=(raw>>15)&15
            cv=raw&4095
            red_id=compressed[sd][min(q,3)]
            w=red_id|(cv<<16)|(h<<28)|(q<<32)|(dest<<35)
            assert dest<np and 1<=h<=13 and h%2 and q<=7 and red_id<65536
            if w not in move_id:move_id[w]=len(move_id)
            lookup[raw]=move_id[w]
        assert not f.read(1)
        moves=list(move_id)
        assert len(sets)<65536
        print("high" if high else "low",
              "sets",len(sets),"trims",nr,"base",len(base),"panel",len(panel),"moves",len(moves),
              "baseTerms",sum(sets[i].bit_count() for i in base_id),
              "inputs",sum(sets[w&65535].bit_count() for w in moves),
              "maxBits",max(s.bit_count() for s in sets),"maxValue",max(s.bit_length() for s in sets))
        return dict(sets=sets,reduced=red,basic=base,panel=panel,move=moves), lookup


from struct import pack
def prepare_lookup(source):
    for side in ('low','high'):
        vals,lookup=read_book(source/(side+'.obs'),side=='high')
        with (source/(side+'.lut')).open('xb') as f:
            f.write(pack('<I',len(lookup)))
            for raw,i in sorted(lookup.items()):
                f.write(pack('<QH',raw,i))
        del vals,lookup
if __name__=='__main__':
    prepare_lookup(Path(sys.argv[1]))

