#!/usr/bin/env python3
"""Turn the streamed graph into ordinary Lean binary literals and local row proofs."""
import json
import math
import struct
import sys
from pathlib import Path
from make_table import blocks, combine, emit, tree

PER = 2048
SEGMENT = 256
TERM = 1 << 25

def headers(src,out,n):
    names=[]
    total=math.ceil(n/PER)
    with (src/'heads.bin').open('rb') as raw,(src/'prices.bin').open('rb') as costs:
        for j in range(0,total,SEGMENT):
            e=min(j+SEGMENT,total)
            k=j//SEGMENT
            code=[]
            for i in range(j,e):
                count=min(n-i*PER,PER)
                bs=bytearray(raw.read(15*count))
                prices=costs.read(count)
                assert len(bs)==15*count and len(prices)==count
                for ix,q in enumerate(prices):
                    off=ix*15+4
                    assert 0<q<=((bs[off]>>4)|((bs[off+1]&3)<<4))<=63
                    bs[off]=(bs[off]&15)|((q&15)<<4)
                    bs[off+1]=(bs[off+1]&252)|(q>>4)
                file=f'data/head{i:05d}.bin'
                with (out/file).open('xb') as f:f.write(bs)
                code.append(f'private def h{i} : Nat := natLE% "{file}" bytes {len(bs)}')
            t=tree(j,e,lambda i:f'h{i}')
            code.append(f'def b{k} (j : Nat) : Nat := {t}')
            name=f'FourteenHeader{k:03d}'
            emit(out,name,['FourteenBinaryNat'],'\n'.join(code)+'\n','Witness.Heads')
            names.append(name)
        assert raw.read(1)==costs.read(1)==b''
    chooser=tree(0,len(names),lambda i:f'Heads.b{i} j')
    code=f"""
private def routeHeader (k j : Nat) : Nat := {chooser.replace("Nat.blt j ", "Nat.blt k ")}

def header (i : Nat) : Nat :=
  let j := i / {PER}
  (routeHeader (j / {SEGMENT}) j >>> (120*(i % {PER}))) &&& 0xffffffffffffffffffffffffffffff
"""
    emit(out,'FourteenHeaders',names,code)
    return names

def read_detail(f,n,count):
    x=struct.unpack('<Q',f.read(8))[0]
    m=x>>55
    assert m<=7
    z=x&((1<<55)-1)
    for j,t in enumerate(struct.unpack(f'<{m}I',f.read(4*m))):
        assert 0<=t<n or TERM<=t<TERM+count
        z|=t<<(55+26*j)
    assert 0<=z<1<<237
    return z

def build_control(out,n,count,first,q):
    imports=['FourteenHeaders','FourteenLowBinary','FourteenHighBinary',
             'FourteenPatternBinary','FourteenQuick']
    code=f"""
def graph : Graph :=
  ⟨Low.book, High.book, Low.Lowmark, High.Highmark, byPattern, {count},
    header, fun _ => 0, {n}, 0x{first:x}⟩

theorem initial : graph.initial {q}=true := by decide +kernel
#print axioms initial
"""
    emit(out,'FourteenGraphData',imports,code)
    imports=['FourteenGraphData','FourteenLowChecked','FourteenHighChecked',
             'FourteenPatternChecked']
    code="""
theorem prepared : Prepared graph :=
  ⟨Low.checked, High.checked, Low.marked, High.marked, Pat.valid⟩

#print axioms prepared
"""
    emit(out,'FourteenGraphPrepared',imports,code)

def leaf(out,id,l,values,inner):
    tag=f'{id:04d}'
    u=l+len(values)
    key='details'+tag
    code=blocks(out,key,237,values)
    code+=f"""
private def feed{tag} (i : Nat) : Nat := {key} (i-{l})
private def shard{tag} := graph.withStream feed{tag}
"""
    groups=[]
    for i in range(l,u,inner):
        k=min(u-i,inner)
        name=f'block{i}'
        code+=f'private theorem {name} : Range shard{tag}.quickCheck {i} {i+k} := Range.of_span (n := {k}) (by decide +kernel)\n'
        groups.append(name)
    name=f'section{tag}'
    code+=f"""
theorem {name} : Covered graph {l} {u} :=
  Covered.of_quick (D := feed{tag}) {combine(groups,"Range.join")}

#print axioms {name}
"""
    module='FourteenRows'+tag
    emit(out,module,['FourteenGraphData'],code,'Witness.Rows')
    return module,name,l,u

def collect(out,parts,granularity):
    groups=[]
    for i in range(0,len(parts),granularity):
        chosen=parts[i:i+granularity]
        l=chosen[0][2]
        u=chosen[-1][3]
        tag=f'{len(groups):03d}'
        name=f'page{tag}'
        code=f"""
theorem {name} : Covered graph {l} {u} :=
  {combine([c[1] for c in chosen],"Covered.join")}

#print axioms {name}
"""
        module='FourteenPages'+tag
        emit(out,module,[c[0] for c in chosen],code,'Witness.Rows')
        groups.append((module,name,l,u))
    return groups

def graph(src,out,q=32,first_size=4096,size=32768,inner=64):
    data=json.loads((out/'info.json').read_text(encoding='utf-8'))
    count=data['count']
    n=(src/'heads.bin').stat().st_size//15
    assert 0<n<TERM and count<=1<<20
    header_names=headers(src,out,n)
    plan=[('headers',header_names),('header-index',['FourteenHeaders']),
          ('graph-data',['FourteenGraphData'])]
    parts=[]
    with (src/'links.bin').open('rb') as f:
        first=read_detail(f,n,count)
        assert (first&((1<<55)-1))==0
        build_control(out,n,count,first>>55,q)
        l=0
        while l<n:
            end=min(l+(size if parts else first_size),n)
            values=[read_detail(f,n,count) for i in range(l,end)]
            parts.append(leaf(out,len(parts),l,values,inner))
            l=end
            if len(parts)%20==0:print('prepared',len(parts),'shards',l,'rows',flush=True)
        assert not f.read(1)
    pages=collect(out,parts,16)
    plan.append(('rows',[p[0] for p in parts]))
    plan.append(('pages',[p[0] for p in pages]))
    plan.append(('prepared',['FourteenGraphPrepared']))
    imports=[p[0] for p in pages]+['FourteenGraphPrepared','FourteenControlRaise']
    code=f"""
theorem all_rows : Covered graph 0 {n} :=
  {combine(['Rows.'+p[1] for p in pages],'Covered.join')}

theorem control{q} : Control {q} :=
  prepared.control_of_covered all_rows initial

theorem control43 : Control 43 := control{q}.raise (by decide)

#print axioms all_rows
#print axioms control{q}
#print axioms control43
"""
    emit(out,'FourteenTableFinal',imports,code)
    plan.append(('final',['FourteenTableFinal']))
    with (out/'graph.json').open('x',encoding='utf-8') as f:
        json.dump(plan,f,indent=2)
        f.write('\n')
    print('rows',n,'patterns',count,'modules',sum(len(x) for _,x in plan),'q',q)

if __name__=='__main__':
    graph(Path(sys.argv[1]),Path(sys.argv[2]))

