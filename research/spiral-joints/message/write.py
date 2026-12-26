"""Writes a text into the wall of a spiral, as a finite start for Langton's ant.

    python write.py TEXT OUTPUT            text, as UTF-8, three bits per distance
    python write.py --numbers 3,0,7 OUTPUT the distances 64 + 8 k themselves

The start is `JointMessage.start ks` of JointMessage.lean, moved so that the ant is at 0 0 (it faces north, y points up);
the finite data are read from the Lean files. OUTPUT gets one black square `x y` per line.
`read_message.rs` gets the text back with nothing but the rule of the ant.
"""
import os,re,sys
ROOT=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','..')
def number(file,name):
    return int(re.search(r'^def %s : Nat := (0x[0-9a-f]+)'%name,open(os.path.join(ROOT,file),encoding='utf8').read(),re.M)[1],16)
def squares(n):
    """the packed boards of JointChainRun: bit (y+144)*288 + x+184 + 64"""
    n>>=64; return {(i%288-184,i//288-144) for i,c in enumerate(bin(n)[:1:-1]) if c=='1'}
EX=[(-11,-2),(-11,2),(21,34),(24,37)]            # the four extra squares of a pair
def g(c,p,k,y): return y if y<c else y-k*p if y>=c+k*p else c-p+(y-c)%p
def start(ks):
    base=squares(number('JointMessageDataE.lean','N0')); pattern={(x,y-22) for x,y in squares(number('JointMessageWords.lean','CN'))}
    rows=[22]
    for k in ks: rows.append(rows[-1]+64+8*k)
    pad=sum(16+2*k for k in ks); window={r+v for r in rows[1:] for v in range(-2,42)}; by={}
    for x,y in base: by.setdefault(y,[]).append(x)
    B={(x,b) for b in range(-144,336+4*pad) for x in by.get(g(156,4,pad,b),()) if not (b in window and x>=-77)}
    for r in rows[1:]: B|={(x,r+v) for x,v in pattern if x>=-77 and -2<=v<42}|{(r+x,r+v) for x,v in EX}
    return {(x-24,y) for x,y in B}
def numbers(text):
    bits=''.join('{:08b}'.format(b) for b in text.encode('utf8')); bits+='0'*(-len(bits)%3)
    return [int(bits[i:i+3],2) for i in range(0,len(bits),3)]
if __name__=='__main__':
    ks=[int(z) for z in sys.argv[2].split(',')] if sys.argv[1]=='--numbers' else numbers(sys.argv[1]); out=sys.argv[-1]
    B=sorted(start(ks)); open(out,'w',newline='\n').write(''.join('%d %d\n'%q for q in B))
    print('numbers',ks); print(len(ks)+1,'pairs of joints,',len(B),'black squares')
