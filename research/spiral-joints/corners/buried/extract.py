# read hits from bury output, replay each, extract the final corner as one/two words, add new ones to the pool
import sys,re
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import check_buried as B
from check_buried import V,J,paint,walk,CORNERS,G
def final(corner,phase,kind,squares,laps=44):
    # like simulate, but returns words and starts of the last laps
    words=CORNERS[corner]; dy=walk(words[0],0,0,0)[2]; size=8*laps+100-(8*laps)%4; size-=size%4; start=size+(2 if kind=='in' else 0)
    def lap(m):
        t=m%2;x=start-6*m;w=''
        if kind=='in': a=26+2*t; w+=V*((x-a)//4)+J[t]; x=a-6
        w+=V*((x-2*m)//4)+words[(m+phase)%len(words)]; y=2*m+dy
        if kind=='out': b=dy+20-2*t; w+=V*((b-y)//4)+J[t]; y=b+6
        return w+V*((size+60-6*m-y)//4+1)
    g=paint([(lap(m),start-6*m,2*m,0) for m in range(9)])
    for q in squares: g[q]=True
    R=[]
    for m in range(laps):
        x,y,h=start-6*m,2*m,0;w=[];P=[];n=0
        while y<size-6*m:
            b=V[n%32]=='L' if n<96 else g.get((x,y),False)
            P.append((x,y)); g[x,y]=not b; w.append('L' if b else 'R'); n+=1; h=(h+(3 if b else 1))%4; x+=(0,1,0,-1)[h]; y+=(1,0,-1,0)[h]
            if n>80000: return None
        w=''.join(w); i=0
        while w.startswith(V,i): i+=32
        # back from the end: last clean run
        j=max((k for k in range(i,len(w)-96) if w.startswith(V*3,k) and not w.startswith(V,k-32)),default=None)
        if j is None: return None
        tail=w[j:]; k=0
        while tail.startswith(V,k): k+=32
        if len(tail)-k>=32: return None
        R.append((w[i:j],P[i],P[j]))
    a,b=R[-2],R[-1]; m=laps-2
    if R[-4][0]!=a[0] or R[-3][0]!=b[0]: return None
    sa,sb=a[1][0]-2*m,b[1][0]-2*m-2; s=max(sa,sb); ea,eb=a[2][1]-2*m,b[2][1]-2*m-2; e=max(ea,eb)
    if (sa-sb)%4 or (ea-eb)%4: return None
    W=[V*((s-sa)//4)+a[0]+V*((e-ea)//4), V*((s-sb)//4)+b[0]+V*((e-eb)//4)]
    if walk(W[0],0,0,0)[1:]!=walk(W[1],0,0,0)[1:]: return None
    d=walk(W[0],0,0,0)[1:]
    if W[0]==W[1]: return [W[0]],d
    # word used on even laps first (m even here)
    return W,d
if __name__=='__main__':
    pool={tuple(sorted(v)):k for k,v in CORNERS.items()}; edges=[]; new=open('pool.txt','a'); 
    try:
        for l in open('pool_all.txt'): z=l.split(); CORNERS[z[0]]=z[1:]; pool[tuple(sorted(z[1:]))]=z[0]
    except FileNotFoundError: pass
    cur=None
    for f in sys.argv[1:]:
        for l in open(f):
            m=re.match(r'(\S+) ph(\d) (\S+) unaided',l)
            if m: cur=(m[1],int(m[2]),m[3]); continue
            sq=[tuple(map(int,z)) for z in re.findall(r'\((-?\d+), (-?\d+)\)',l.split('squares')[1])]
            r=final(*cur,sq)
            if not r: print(cur,sq,'NOT SETTLED/BAD'); continue
            W,d=r; key=tuple(sorted(W)); isnew=key not in pool
            if isnew:
                n='n'+'_'.join(str(len(z)) for z in sorted(W,key=len))+'_%d'%len(pool); pool[key]=n; CORNERS[n]=W; print(n,*W,file=new); open('pool_all.txt','a').write(' '.join([n]+W)+'\n')
            print(cur,sq,'->',pool[key],[len(z) for z in W],d,'residue',(d[0]+d[1])%4,'NEW' if isnew else '')
