V="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"; D=[(0,1),(1,0),(0,-1),(-1,0)]
from collections import defaultdict
def walk(w,x=0,y=0,h=0):
    P=[]
    for c in w: P.append((x,y)); h=(h+(3 if c=='L' else 1))%4; x+=D[h][0]; y+=D[h][1]
    return P,(x,y,h)
def check(W,sig=(2,2),k=16,m=8):
    w=V*k+W+V*k; P,e=walk(w); n=defaultdict(int)
    for p in P: n[p]+=1
    a={};seen=defaultdict(int);s0=32*(k-m);s1=len(w)-32*(k-m);bad=0
    for t,(c,p) in enumerate(zip(w,P)):
        if s0<=t<s1:
            q=(p[0]+sig[0],p[1]+sig[1]);par=0
            for _ in range(200): par^=n.get(q,0)&1; q=(q[0]+sig[0],q[1]+sig[1])
            if (par^(seen[p]&1))!=(c=='L'): bad+=1
        seen[p]+=1
    fm=-99999;bt=0;col=defaultdict(list)
    for x,y in P: fm=max(fm,y-x);bt=max(bt,fm-(y-x));col[y-x].append(y)
    span=max(max(v)-min(v)+1 for v in col.values())
    _,d=walk(W); return bad,bt,span,d
if __name__=='__main__':
    S=set()
    for f,N in [('L_594',150000),('T_2888',200000)]:
        L=open(f+'.txt').read().split('\n'); r,c,h=map(int,L[0].split())
        g={(j,-i):1 for i,l in enumerate(L[1:]) for j,ch in enumerate(l) if ch=='X'}
        x,y=c,-r;w=[]
        for t in range(N):
            v=g.get((x,y),0);w.append('RL'[v]);g[x,y]=v^1;h=(h+(3 if v else 1))%4;x+=D[h][0];y+=D[h][1]
        w=''.join(w);R=[];i=0
        while 1:
            i=w.find(V*3,i)
            if i<0:break
            j=i
            while w[j:j+32]==V:j+=32
            R.append((i,j));i=j
        for a,b in zip(R[len(R)//2:],R[len(R)//2+1:]): S.add(w[a[1]:b[0]])
    for W in sorted(S,key=len): print(len(W),W if len(W)<60 else '',{s:check(W,s) for s in[(2,2),(-2,2),(2,-2)]})
    print('V only',check(''))
