"""Local collision of a joint with a concave corner, lap by lap, without building a closed spiral.
Frame: incoming wall travels -x (outside +y); outgoing wall travels +y (outside +x); corner moves (+2,+2) per lap.

Usage: python local.py control|single|combo|sep. PHASE marks layouts that do not fit the wall period."""
import os, sys
from multiprocessing import Pool
V="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"; Q="LRRLRRRRLLLLRLRRRRLRRRRLLLLRLR"; C="LLLLRRRRLRLLLLRLRRRRLLLLRLR"
J=["RRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRLRRRRLLLLRLR","RRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLR"]
D=[(0,1),(1,0),(0,-1),(-1,0)]
def walk(w,x,y,h):
    P=[]
    for c in w:
        P.append((x,y)); h=(h+(3 if c=='L' else 1))&3; x+=D[h][0]; y+=D[h][1]
    return P,x,y,h
def paint(laps):
    """laps: (word,x,y,h). Returns initial colours, or None if the laps contradict each other."""
    init={};now={}
    for m,(w,x,y,h) in enumerate(laps):
        P,*_=walk(w,x,y,h)
        for p,c in zip(P,w):
            b=c=='L'
            if p in now:
                if now[p]!=b: return None
            else: init[p]=b
            now[p]=not b
    return init

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'families'))
from check_word import K
C137="RRRLRLLLLRRRRLRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRLLLLRRLLRLRRRRLRLLRRLLRRLRLLRRRRLLRLRRLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
def corners(jmax=8,stairs=3):
    r={}
    for j in range(jmax+1): r['QjC%d'%j]=Q*j+C; r['VQjC%d'%j]=V[:22]+Q*j+C
    for k in range(stairs):
        for m in range(stairs): r['stair%d%d'%(k,m)]=C+V*k+K+V*m+C
    r['c137']=C137
    return r
XS=600; YS=600
def laps_for(core,inn,out,n,xc=0):
    """inn: list of (x of the 44 start, parity) sorted upstream first; out: list of (y of the 44 start, parity)."""
    laps=[]; X0=XS+(2 if len(inn)%2 else 0)
    for m in range(n):
        xs=X0-6*m; w='' ; x=xs
        for xj,p in inn:
            t=(m+p)%2; a=xj+2*t; assert (x-a)%4==0 and x>=a,('phase in',m,x,a); w+=V*((x-a)//4)+J[t]; x=a-6
        a=xc+2*m; assert (x-a)%4==0 and x>=a,('phase corner',m,x,a); w+=V*((x-a)//4)+core
        dx,dy,h=walk(core,0,0,0)[1:]; assert h==1; y=2*m+dy
        for yj,p in out:
            t=(m+p)%2; b=yj-2*t; assert (b-y)%4==0 and b>=y,('phase out',m,y,b); w+=V*((b-y)//4)+J[t]; y=b+6
        w+=V*((YS+100-6*m-y)//4+1); laps.append((w,xs,2*m,0))
    return laps
def middle(w):
    i=0
    while w.startswith(V,i): i+=32
    j=len(w); return w[i:],i//32
def toks(w):
    r=[];i=0
    while True:
        k=w.find(V*3,i)
        if k<0: r.append(w[i:]); break
        r.append(w[i:k]); j=k
        while w[j:j+32]==V: j+=32
        r.append((j-k)//32); i=j
    return r
def run(core,inn,out,kpred,M,lim=400000):
    init=paint(laps_for(core,inn,out,kpred))
    if init is None: return 'BADPAINT',0,[]
    g=dict(init); log=[]; X0=XS+(2 if len(inn)%2 else 0)
    for m in range(M):
        x,y,h=X0-6*m,2*m,0; w=[]; stop=YS-6*m; n=0
        while y<stop:
            b=(V[n%32]=='L') if n<96 else g.get((x,y),False); g[x,y]=not b; w.append('L' if b else 'R'); h=(h+(3 if b else 1))&3; x+=D[h][0]; y+=D[h][1]; n+=1
            if n%2000==0:
                if n>8000 and w[-1200:-104]==w[-1096:]: return 'highway',m,log
                if n>lim: return 'limit',m,log
                if max(abs(x),abs(y))>1500: return 'edge',m,log
        t=toks(''.join(w)); log.append([a if isinstance(a,int) else len(a) for a in t]); last=t
        if t[0]!='' : return 'startcut',m,log
        words=[a for a in t if not isinstance(a,int)]
        if x>250 or len(words)<2: return 'odd',m,log
    return 'ALIVE',M,log+[[a if isinstance(a,int) or len(a)<60 else a for a in last]]
def setups(core,g,side,sep=None):
    """single joints: 44 start such that phases fit; both parities."""
    dx,dy,_=walk(core,0,0,0)[1:]; r=[]
    for p in (0,1):
        # incoming: x_start(44)+2t-6 = corner + 4g at lap 0
        xj=4*g+6-2*p
        yj=dy+4*g+2*p
        r.append((p,xj,yj))
    return r
def job(a):
    name,core,kind,inn,out,kp,M=a
    try: res=run(core,inn,out,kp,M)
    except AssertionError as e: res=('PHASE',0,[str(e)])
    return name,kind,res
if __name__=='__main__':
    mode=sys.argv[1]; T=[]; cs=corners()
    if mode=='control':
        for n in cs: T.append((n,cs[n],'none',[],[],14,45))
        for n in ('QjC0','VQjC0','QjC1'):
            for p in (0,1):
                _,xj,yj=setups(cs[n],10,0)[p]
                T.append((n,cs[n],'pair-in p%d'%p,[(xj+6,p),(xj,p)],[],14,45)); T.append((n,cs[n],'pair-out p%d'%p,[],[(yj,p),(yj+6,p)],14,45))
    if mode=='single':
        for n in cs:
            for p in (0,1):
                _,xj,yj=setups(cs[n],10,0)[p]
                T.append((n,cs[n],'in p%d'%p,[(xj,p)],[],14,60)); T.append((n,cs[n],'out p%d'%p,[],[(yj,p)],14,60))
    if mode in('combo','sep'):
        J2=corners(5,2)
        for n in J2:
            core=J2[n]; dy=walk(core,0,0,0)[2]
            for p in (0,1):
                for q in (0,1):
                    xj=lambda g,p:4*g+6-2*p
                    yj=lambda g,p:dy+4*g+2*p
                    if mode=='combo':
                        for e in range(-7,8): T.append((n,core,'in+out p%d q%d d%d'%(p,q,e),[(xj(11,p),p)],[(yj(11+e,q),q)],10,70))
                    else:
                        # second joint upstream / downstream of the first: exact phase needs a 6-step offset
                        for e in range(0,9):
                            a=xj(10,p); b=a+6+4*e+2*p-2*q; T.append((n,core,'in,in p%d q%d d%d'%(p,q,e),[(b,q),(a,p)],[],10,70))
                            a=yj(10,p); b=a+6+4*e-2*p+2*q; T.append((n,core,'out,out p%d q%d d%d'%(p,q,e),[],[(a,p),(b,q)],10,70))
    import collections; S=collections.Counter()
    with Pool(5) as P:
        for n,k,(r,m,log) in P.imap(job,T):
            S[k.split()[0],r]+=1; last=log
            if mode=='single' and ' p0' in k and k[:2]=='in' and n in('QjC0','VQjC0','QjC3','c137'): print(n,k,r,m,[[z for z in l if z] for l in log[-8:]])
            if r!='highway': print(n,k,r,'lap',m,'|',log[0] if log else '','|',[[z for z in l if z] for l in (log[-7:] if r!='ALIVE' else log[-4:])])
    print(dict(S))
