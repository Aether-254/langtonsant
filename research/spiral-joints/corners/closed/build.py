import itertools,sys
V="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"; D=[(0,1),(1,0),(0,-1),(-1,0)]
C27="LLLLRRRRLRLLLLRLRRRRLLLLRLR"; Q="LRRLRRRRLLLLRLRRRRLRRRRLLLLRLR"
def load(f):
    L=open('../davi/'+f+'.txt').read().split('\n'); r,c,h=map(int,L[0].split())
    return {(j,-i) for i,l in enumerate(L[1:]) for j,ch in enumerate(l) if ch=='X'},(c,-r,h)
def sim(bl,ant,N):
    g=dict.fromkeys(bl,1);x,y,h=ant;w=[]
    for t in range(N):
        v=g.get((x,y),0);w.append('RL'[v]);g[x,y]=v^1;h=(h+(3 if v else 1))%4;x+=D[h][0];y+=D[h][1]
    return ''.join(w)
def toks(w):
    R=[];i=0
    while 1:
        i=w.find(V*3,i)
        if i<0:break
        j=i
        while w[j:j+32]==V:j+=32
        R.append((i,(j-i)//32));i=j
    return [(n,w[s+32*n:t]) for (s,n),(t,_) in zip(R,R[1:])]
def walk(w,x=0,y=0,h=0):
    P=[]
    for c in w: P.append((x,y));h=(h+(3 if c=='L' else 1))%4;x+=D[h][0];y+=D[h][1]
    return P,x,y,h
def words():
    s={}
    for f in('L_594','plus_1142'):
        for n,w in toks(sim(*load(f),400000))[-40:]: s[len(w)]=w
    return s
S=words(); a,b=S[303],S[363]; C49=S[49]; assert C49==V[:22]+C27
i=next(i for i in range(304) if b[:i]==a[:i] and b[i+60:]==a[i:] and b[i:i+30]==b[i+30:i+60]); r=b[i:i+30]
assert r in Q*2
base=a
while base[i:i+30]==r: base=base[:i]+base[i+30:]
nr=(303-len(base))//30
def X(k): return base[:i]+r*k+base[i:]   # k copies of the 30-step piece
print('convex base',len(base),'copies in 303 word:',nr, 'disp/turn',[walk(X(k))[1:] for k in range(4)],'V',walk(V)[1:],'27',walk(C27)[1:],'49',walk(C49)[1:])
def lap(cs,ns): return ''.join(V*n+c for n,c in zip(ns,cs))
def dirs(cs):
    h=0;o=[]
    for c in cs: o.append(h);h=walk(c,0,0,h)[3]
    return o,h
def solve(cs,conc,ns0):
    """closure: lap displacement = shift of corner 0's wall start; growing walls +1 per lap"""
    o,h=dirs(cs)
    if h: return None
    m=len(cs); x=y=0;hh=0
    for c in cs: _,x,y,hh=walk(c,x,y,hh)
    adv=[walk(V,0,0,q)[1:3] for q in range(4)]
    # start of wall 0 moves outward by 2 (normal) and, as end of corner m-1 (convex), backwards by 2
    d=(adv[0][0]//4,adv[0][1]//4)
    e=(walk(C49)[1:]) # unused
    left=(-d[1],d[0]); out=(-left[0],-left[1]) # laps turn left, so outside is on the right
    want=(-2*d[0]+2*out[0],-2*d[1]+2*out[1])
    ns=list(ns0); 
    def tot(): return (x+sum(n*adv[q][0] for n,q in zip(ns,o)),y+sum(n*adv[q][1] for n,q in zip(ns,o)))
    t=tot(); dx,dy=want[0]-t[0],want[1]-t[1]
    if dx%4 or dy%4: return None
    return dx//4,dy//4,o,adv
def grow(cs): # wall i grows iff between two convex corners
    m=len(cs); return [int(len(cs[k])>120 and len(cs[k-1])>120) for k in range(m)]
def check(cs,ns,K):
    g=grow(cs);col={};first={};x=y=h=0;news=[];
    for m in range(K):
        w=lap(cs,[n+m*q for n,q in zip(ns,g)]);P,x,y,h=walk(w,x,y,h);bad=0
        for c,p in zip(w,P):
            if p in col:
                if col[p]==c: return None,(m,p)
            else: first[p]=c; bad+=c=='L'
            col[p]=c
        news.append(bad)
    return first,news
