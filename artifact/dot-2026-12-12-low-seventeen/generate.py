"""Generate first-fork shards.  The Lean kernel checks the generated paths."""
import sys
from pathlib import Path
from dataclasses import dataclass

def stencil():
    s={(-2,-1),(2,-2),(2,-3),(2,-4),(2,-6),(1,-1),(-1,-4),(3,-5),
       (1,-5),(0,-3),(0,-2),(1,-3),(4,-4),(1,-4),(-1,0),(0,-5),
       (0,-1),(0,0),(-1,1),(-2,0),(2,-5),(1,-6),(-1,-3)}
    x,y,d=22,26,0
    s={(x+u,y+v) for u,v in s}
    for _ in range(832):
        d=(d+(-1 if (x,y) in s else 1))%4
        s^={(x,y)}
        x+=dx[d]; y+=dy[d]
    assert (x,y,d)==(6,10,0)
    return sum(1<<((x+5)+35*(y+5)) for x,y in s
               if -4<=x<=28 and -4<=y<=28 and x+y<=48)

dx,dy=[0,1,0,-1],[1,0,-1,0]
directions=['north','east','south','west']
start=(2360,11,15,0,stencil(),0,0,0)
threshold=8500

@dataclass
class Tree:
    state: tuple
    count: int
    left: object=None
    right: object=None

def solve(a,b,state):
    n,x,y,d,m,k,r,s=state
    while x>=a and y>=b:
        assert x<=33 and y<=33 and x+y<=58 and n>0
        n-=1
        bit=1<<(x+35*y)
        e=(d+(-1 if m&bit else 1))%4
        if not k&bit and x<a+7 and y<b+7 and (x<a+3 or r in (0,x)) and (y<b+3 or s in (0,y)):
            f=(e+2)%4
            l=solve(a,b,(n,x+dx[e],y+dy[e],e,m^bit,k|bit,r,s))
            t=solve(a,b,(n,x+dx[f],y+dy[f],f,m,k|bit,r if x<a+3 else x,s if y<b+3 else y))
            size=state[0]-n+l.count+t.count
            return Tree(state,size) if size<=(3000 if (a,b)==(1,2) else threshold) else Tree(state,size,l,t)
        x+=dx[e];y+=dy[e]
        d=e;m^=bit
    return Tree(state,state[0]-n)

def render(a,b):
    root=solve(a,b,start)
    lines=[]
    leaves=[]
    idx=0
    def emit(q):
        nonlocal idx
        t,x,y,d,m,k,r,s=q.state
        if q.left:
            i=emit(q.left)
            j=emit(q.right)
            proof=f'\n  join (v := p{i}) (w := p{j}) (by decide +kernel) ok{i} ok{j}'
        else:
            leaves.append(q.count)
            proof=' by decide +kernel'
        h=idx
        idx+=1
        lines.append(f'private def p{h} : Cursor := ⟨{t},{x},{y},.{directions[d]},0x{m:x},0x{k:x},{r},{s}⟩')
        lines.append(f'private theorem ok{h} : checked {a} {b} p{h} = true :={proof}\n')
        return h
    final=emit(root)
    ns=f'Shard{a}{b}'
    text=f'namespace {ns}\n\n'+'\n'.join(lines)+f'\ntheorem done : launch {a} {b} = true := ok{final}\n\nend {ns}\n'
    print(a,b,root.count,len(leaves),max(leaves),len(text))
    return text

def generate(dest,parts):
    poses=[(a,b)for a in range(1,10)for b in range(1,10)if min(a,b)<=2]
    shards=[render(a,b)for a,b in poses]
    assert len(shards)==32 and sum(parts)==32
    for i,n in enumerate(parts):
        head='import NotchLargeSplit\n\nnamespace LangtonsAnt.LowBlack.WideNotch\n\nset_option maxRecDepth 32000\nset_option maxHeartbeats 6000000\n\n'
        body='\n'.join(shards[:n])
        shards=shards[n:]
        text=head+body+'\nend LangtonsAnt.LowBlack.WideNotch\n'
        (dest/f'NotchLargeCheck{i:02d}.lean').write_text(text)

if __name__=='__main__':
    if len(sys.argv)!=2: raise SystemExit("usage: python3 generate.py OUTPUT_DIRECTORY")
    dest=Path(sys.argv[1])
    dest.mkdir(parents=True,exist_ok=True)
    if any(dest.iterdir()): raise SystemExit("use an empty output directory")
    generate(dest,[1,1,7,1,1,1,6,1,1,1,1,1,1,1,7])
