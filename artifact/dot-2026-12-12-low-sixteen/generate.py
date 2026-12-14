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
    ns='LangtonsAnt.VirginCorner.Gate.'+name
    out=['import FrontierGate','','namespace '+ns,'', 'open LangtonsAnt.VirginCorner.Gate','']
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
    out+=['',f'def masks := {tree(0,len(chunks),False)}',f'def pred := tests .{box} ({a} : Int) masks','','end '+ns]
    (dest / f'Frontier{name}Data.lean').write_text('\n'.join(out)+'\n')
    out=[f'import Frontier{name}Data','','namespace '+ns,'','open LangtonsAnt.VirginCorner.Gate','']
    jobs=[]
    for j,ch in enumerate(chunks):
        base=ch[0]
        ids=[str(m-base) for m in ch]
        offsets=',\n     '.join(','.join(ids[i:i+16]) for i in range(0,len(ch),16))
        jobs.append(f'set_option maxRecDepth 8192 in\nset_option maxHeartbeats 3000000 in\nprivate theorem ok{j} : Holds pred c{j} :=\n  leaf [{offsets}]\n    (by decide +kernel) (by decide +kernel)\n')
    if name=='Seven':
        cuts=[0,len(chunks)//4,len(chunks)//2,(len(chunks)+len(chunks)//2)//2,len(chunks)]
        imports=[]
        for j,label in enumerate('ABCD'):
            lo,hi=cuts[j],cuts[j+1]
            mod=f'FrontierSeven{label}'
            imports.append('import '+mod)
            part=out+jobs[lo:hi]+['set_option maxRecDepth 8192 in',f'theorem part{j} : Holds pred {tree(lo,hi,False)} :=',f'  {tree(lo,hi,True)}','','end '+ns]
            (dest / (mod+'.lean')).write_text('\n'.join(part)+'\n')
        out=imports+out[1:]+['theorem certified : Verified .seven 0 masks := by','  exact ⟨by decide +kernel, down (down part0 part1) (down part2 part3)⟩','','end '+ns]
        (dest / f'Frontier{name}Check.lean').write_text('\n'.join(out)+'\n')
        return
    out+=jobs+['set_option maxRecDepth 8192 in',f'theorem certified : Verified .{box} {a} masks := by',f'  exact ⟨by decide +kernel, {tree(0,len(chunks),True)}⟩','','end '+ns]
    (dest / f'Frontier{name}Check.lean').write_text('\n'.join(out)+'\n')
    print(name,len(ms),len(chunks),[len(c)for c in chunks[:9]])

if __name__ == '__main__':
    if len(sys.argv)!=2:
        raise SystemExit('usage: python3 generate.py OUTPUT_DIRECTORY')
    dest=Path(sys.argv[1])
    dest.mkdir(parents=True, exist_ok=True)
    if any(dest.iterdir()):
        raise SystemExit('use an empty output directory')
    emit('Six','six',6,3,False,0)
    emit('Seven','seven',7,3,False,0)
    emit('ShortA','short',7,6,True,0)
    emit('ShortB','short',7,6,True,1)
