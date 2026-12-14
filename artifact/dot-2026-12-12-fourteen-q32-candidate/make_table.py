#!/usr/bin/env python3
"""Build compact ordinary-kernel graph and panel data from a replayed candidate."""
import struct
from math import ceil
from pathlib import Path
from prep_lookup import read_book
import sys

def emit(out,name,imports,body,ns='Witness'):
    n='LangtonsAnt.Fourteen.Table.'+ns
    with (out/(name+'.lean')).open('x',encoding='utf-8') as f:
        for m in imports:f.write(f'import {m}\n')
        f.write(f'\nnamespace {n}\nset_option maxHeartbeats 0\nset_option maxRecDepth 120000\nset_option Elab.async false\n\n')
        f.write(body)
        f.write(f'\nend {n}\n')

def tree(lo,hi,v):
    if hi==lo+1:return v(lo)
    mid=(lo+hi)//2
    return f'(bif Nat.blt j {mid} then {tree(lo,mid,v)} else {tree(mid,hi,v)})'

def pack(xs,w):
    if w%8==0:return b''.join(x.to_bytes(w//8,'little') for x in xs)
    bs=bytearray()
    z=n=0
    for x in xs:
        assert 0<=x<(1<<w)
        z|=x<<n
        n+=w
        bs.extend((z&((1<<(n//8*8))-1)).to_bytes(n//8,'little'))
        z>>=(n//8*8);n%=8
    if n:bs.append(z)
    return bytes(bs)

def blocks(out,typ,w,xs,block=32768):
    n=1<<((8*block//w).bit_length()-1)
    assert len(xs) and max(xs)<1<<w
    folder=out/'data'
    folder.mkdir(exist_ok=True)
    code=[]
    for i in range(0,len(xs),n):
        k=i//n
        raw=pack(xs[i:i+n],w)
        file=f'{typ}{k:05d}.bin'
        with (folder/file).open('xb') as f:f.write(raw)
        code.append(f'private def {typ}{k} : Nat := natLE% "data/{file}" bytes {len(raw)}')
    chooser=tree(0,ceil(len(xs)/n),lambda k:f'{typ}{k}')
    if len(xs)<=n:
        code.append(f'def {typ} (i : Nat) : Nat := ({typ}0 >>> ({w}*(i%{n}))) &&& 0x{(1<<w)-1:x}')
    else:
        code.append(f'private def seek{typ} (j : Nat) : Nat := {chooser}')
        code.append(f'def {typ} (i : Nat) : Nat := (seek{typ} (i/{n}) >>> ({w}*(i%{n}))) &&& 0x{(1<<w)-1:x}')
    return '\n'.join(code)+'\n'

def make_side(src,out,upper):
    side='High' if upper else 'Low'
    vals,lut=read_book(src/(side.lower()+'.obs'),upper)
    del lut
    code=[]
    for typ,xs in vals.items():
        w=dict(sets=4096,reduced=48,basic=240,panel=256,move=50)[typ]
        code.append(blocks(out,side+typ,w,xs))
    marks=[sum(1<<i for i in range(1,15) if vals['sets'][(p>>(16*i))&65535]) for p in vals['panel']]
    code.append(blocks(out,side+'mark',15,marks))
    argv=', '.join(side+t for t in vals)
    count=[len(vals[t]) for t in ('reduced','basic','panel','move')]
    code.append('def book : Book := ⟨'+argv+', '+', '.join(map(str,count))+'⟩\n')
    emit(out,'Fourteen'+side+'Binary',['FourteenMarks','FourteenBinaryNat'],'\n'.join(code),'Witness.'+side)
    return count

def make_patterns(src,out):
    with (src/'patterns.bin').open('rb') as f:
        xs=[]
        def base(digits):
            assert max(digits)<32768
            return sum(v<<(15*i) for i,v in enumerate(digits))
        for t in struct.iter_unpack('<43H',f.read()):
            e,q,n,h,p,f=t[:6]
            care=base(t[6:22]);flip=base(t[22:38]);want=base(t[38:])
            assert max(e,q,h,p,f)<=15 and n<512
            assert max(care,flip)<1<<135 and want<1<<75
            xs.append(e|(q<<4)|(n<<8)|(h<<17)|(p<<21)|(f<<25)|(care<<29)|(flip<<164)|(want<<299))
    code=blocks(out,'patterns',374,xs)+"""
def byPattern (i : Nat) : Pattern :=
  let t := patterns i
  ⟨t &&& 15, (t >>> 4) &&& 15, (t >>> 8) &&& 511,
    (t >>> 17) &&& 15, (t >>> 29) &&& 0x7fffffffffffffffffffffffffffffffff,
    t >>> 299, (t >>> 164) &&& 0x7fffffffffffffffffffffffffffffffff,
    (t >>> 21) &&& 15, (t >>> 25) &&& 15⟩
"""
    emit(out,'FourteenPatternBinary',['FourteenGraph','FourteenBinaryNat'],code)
    return len(xs)

def detail(f,remap=lambda x:x):
    t=int.from_bytes(f.read(8),'little')
    v=t&((1<<55)-1)
    for j in range(t>>55):
        a=int.from_bytes(f.read(4),'little')
        if a<1<<25:a=remap(a)
        v|=a<<(55+26*j)
    return v


def combine(names,op):
    if len(names)==1:return names[0]
    mid=len(names)//2
    return f'({op} {combine(names[:mid],op)} {combine(names[mid:],op)})'

def batch(out,base,imports,f,rows,inner,outer,ns,public=None):
    parts=[]
    for l in range(0,rows,outer):
        u=min(rows,l+outer)
        tag=f'{l//outer:04d}'
        module='Fourteen'+base+tag
        theorem='segment'+tag
        private=[]
        lines=[]
        for i in range(l,u,inner):
            n=min(u-i,inner)
            name=f'part{i}'
            private.append(name)
            lines.append(f'private theorem {name} : Range {f} {i} {i+n} := Range.of_span (n := {n}) (by decide +kernel)\n')
        lines.append(f'theorem {theorem} : Range {f} {l} {u} := {combine(private,"Range.join")}\n')
        lines.append(f'#print axioms {theorem}\n')
        emit(out,module,imports,'\n'.join(lines),ns)
        parts.append((module,theorem))
    name='Fourteen'+base+'Result'
    body=f'theorem complete : Range {f} 0 {rows} := {combine([p[1] for p in parts],"Range.join")}\n#print axioms complete\n'
    emit(out,name,[p[0] for p in parts],body,ns)
    return name

def prove_side(src,out,side):
    nr,nb,np,nm=make_side(src,out,side=='High')
    flag='true' if side=='High' else 'false'
    roots=[]
    for k,f,n,a,b in [
        ('Trim','book.trimCheck',nr,16,2048),
        ('Base',f'(book.baseCheck {flag})',nb,2,352),
        ('Lift','book.panelCheck',np,32,4096),
        ('Move',f'(book.moveCheck {flag})',nm,8,2048),
        ('Mark',f'(markCheck book {side}mark)',np,64,4096)]:
        roots.append(batch(out,side+k,['Fourteen'+side+'Binary'],f,n,a,b,'Witness.'+side+'.'+k))
    module='Fourteen'+side+'Checked'
    body=f"""
theorem checked : Checked {flag} book :=
  ⟨Trim.complete, Base.complete, Lift.complete, Move.complete⟩

theorem marked : Range (markCheck book {side}mark) 0 book.np := Mark.complete

#print axioms checked
#print axioms marked
"""
    emit(out,module,roots,body,'Witness.'+side)
    return nr,nb,np,nm

def prove_patterns(src,out):
    n=make_patterns(src,out)
    root=batch(out,'Pat',['FourteenPatternBinary','FourteenFastPattern'],
               '(fun i => (byPattern i).fastValid)',n,8,768,'Witness.Pat')
    body=f"""
theorem valid : Range (fun i => (byPattern i).valid) 0 {n} := by
  intro i lo hi
  rw [← Pattern.fastValid_eq]
  exact complete i lo hi

#print axioms valid
"""
    emit(out,'FourteenPatternChecked',[root],body,'Witness.Pat')
    return n

def support(src,out):
    import json
    vals=dict(low=prove_side(src,out,'Low'),high=prove_side(src,out,'High'),
              count=prove_patterns(src,out))
    (out/'info.json').write_text(json.dumps(vals,sort_keys=True)+'\n',encoding='utf-8')
    print(vals)

if __name__=='__main__':
    src=Path(sys.argv[1])
    out=Path(sys.argv[2])
    out.mkdir(exist_ok=True)
    support(src,out)

