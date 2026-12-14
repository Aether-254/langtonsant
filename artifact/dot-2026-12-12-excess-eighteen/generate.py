"""Regenerate finite witnesses only. Soundness is checked by Lean."""
from pathlib import Path
import sys

def closure(w,h,roof,a):
    poses = [(0,y,1) for y in range(h)]
    if not roof:
        poses.extend((x,h-1,2) for x in range(w))
    states={0}
    todo=[0]
    for s in todo:
        for x,y,d in poses:
            if (x+y+d)%2 != a:
                continue
            m=s
            for _ in range(128):
                if not (0<=x<w and 0<=y<h):
                    break
                bit=1<<(x*h+y)
                d=(d+(-1 if m&bit else 1))%4
                m^=bit
                dx,dy=[(0,1),(1,0),(0,-1),(-1,0)][d]
                x+=dx
                y+=dy
            else:
                raise RuntimeError('insufficient certificate fuel')
            if x>=w or y<0 or (roof and y>=h) or m in states:
                continue
            states.add(m)
            todo.append(m)
    return sorted(states)

def emit(name,box,w,h,roof,a,lim=160,span=8192):
    ns='LangtonsAnt.LowBlack.OuterCap.'+name
    out=['import OuterGate','','namespace '+ns,'', 'open LangtonsAnt.VirginCorner.Gate (Cover Holds leaf down)','']
    ms=closure(w,h,roof,a)
    chunks=[]
    for m in ms:
        if not chunks or len(chunks[-1])>=lim or m-chunks[-1][0]>=span:
            chunks.append([])
        chunks[-1].append(m)
    for j,ch in enumerate(chunks):
        base=ch[0]
        bits=sum(1<<(m-base) for m in ch)
        out.append(f'def c{j} : Cover := .leaf {base} 0x{bits:x}')
    def tree(lo,hi,is_proof):
        if hi-lo==1:
            return ('ok' if is_proof else 'c')+str(lo)
        mid=(hi+lo)//2
        l=tree(lo,mid,is_proof)
        r=tree(mid,hi,is_proof)
        head='down' if is_proof else f'Cover.fork {chunks[mid][0]}'
        return f'({head} {l} {r})'
    out+=['',f'def masks := {tree(0,len(chunks),False)}',f'def pred := tests .{box} masks','','end '+ns]
    (dest / f'Outer{name}Data.lean').write_text('\n'.join(out)+'\n')
    out=[f'import Outer{name}Data','','namespace '+ns,'','open LangtonsAnt.VirginCorner.Gate (Cover Holds leaf down)','']
    jobs=[]
    for j,ch in enumerate(chunks):
        base=ch[0]
        ids=[str(m-base) for m in ch]
        offsets=',\n     '.join(','.join(ids[i:i+16]) for i in range(0,len(ch),16))
        jobs.append(f'set_option maxRecDepth 8192 in\nset_option maxHeartbeats 3000000 in\nprivate theorem ok{j} : Holds pred c{j} :=\n  leaf [{offsets}]\n    (by decide +kernel) (by decide +kernel)\n')
    if name=='Tower':
        cuts=[0,len(chunks)//4,len(chunks)//2,len(chunks)]
        imports=[]
        for j,label in enumerate('ABC'):
            lo,hi=cuts[j],cuts[j+1]
            mod=f'OuterTower{label}'
            imports.append('import '+mod)
            part=out+jobs[lo:hi]+['set_option maxRecDepth 8192 in',f'theorem part{j} : Holds pred {tree(lo,hi,False)} :=',f'  {tree(lo,hi,True)}','','end '+ns]
            (dest / (mod+'.lean')).write_text('\n'.join(part)+'\n')
        out=imports+out[1:]+['theorem certified : Verified .tower masks := by','  exact ⟨by decide +kernel, down (down part0 part1) part2⟩','','end '+ns]
        (dest / f'Outer{name}Check.lean').write_text('\n'.join(out)+'\n')
        print(name,len(ms),len(chunks))

def tile(b,a,p,q,r,covers):
    pts=[(p,0) if b else (0,p),(q%7,q//7),(r%7,r//7)]
    for w,h in [(4,5),(7,3)]:
        cover=covers[w]
        for z in [0,1,-1,2,-2,3,-3,4,-4,5,-5,6,-6]:
            if z+w>(13 if b else 7) or z+w<1:continue
            for l in [0,1,-1,2,-2,3,-3,4,-4,5,6]:
                if l+h>(7 if b else 13) or l+h<1:continue
                if (a+z+w-1+l)%2:continue
                m=0
                for x,y in pts:
                    if x>=z+w or y>=l+h:continue
                    if x<z or y<l:break
                    m|=1<<((z+w-1-x)*h+y-l)
                else:
                    if m not in cover:
                        return 117+z+3+(l+4)*10 if w==4 else z+6+(l+2)*13
    raise ValueError((b,a,p,q,r))

def projections():
    covers={4:set(closure(4,5,False,0)),7:set(closure(7,3,False,0))}
    for b in range(2):
      for a in range(2):
        lines=[]
        ns='LangtonsAnt.LowBlack.OuterCap.Project'+str(b)+str(a)
        desc='true' if b else 'false'
        for x in range(7):
            codes=0
            for y in range(49):
                for z in range(49):
                    code=tile(b,a,x,y,z,covers)
                    assert 0<=code<256
                    codes|=code<<(8*(49*y+z))
            lines.append(f'def trace{x} : Nat := 0x{codes:x}')
            lines.append(f'set_option maxRecDepth 18000 in\nset_option maxHeartbeats 3000000 in\ntheorem ok{x} : Checked {desc} {a} {x} trace{x} := by decide +kernel\n')
        head=f'import OuterProject\n\nnamespace {ns}\n\n'
        tail=f'\nend {ns}\n'
        (dest/f'OuterProject{b}{a}.lean').write_text(head+'\n'.join(lines)+tail)

if __name__ == '__main__':
    if len(sys.argv)!=2:
        raise SystemExit('usage: python3 generate.py OUTPUT_DIRECTORY')
    dest=Path(sys.argv[1])
    dest.mkdir(parents=True,exist_ok=True)
    if any(dest.iterdir()):
        raise SystemExit('use an empty output directory')
    emit('Tower','tower',4,5,False,0)
    projections()
