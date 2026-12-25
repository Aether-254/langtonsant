# search the cuts of the fold map and the halves of the growing walls (same tests as `segOK` in Lean)
from shape import V,ev,lap
def okc(lo,hi,c,s): return (s==-4 and c<lo) or (s==0 and lo+4<=c<hi-4) or (s==4 and hi<=c)
def okr(lo,hi,c,s,u,a):
    return (u==-4 and s==0 and lo<=c<hi-4 and c-4*a<lo) or (u==-4 and s==4 and hi<=c+4 and c+4-4*a<hi and lo<=c-4*a) or \
     (u==4 and s==0 and lo+4<=c<hi and hi<=c+4*a) or (u==4 and s==-4 and c-4<lo and lo<=c-4+4*a and c+4*a<hi)
def setup(ws,m0):
    x=y=0;dx,dy=0,1
    for k in range(2*m0): _,(x,y,dx,dy)=ev(lap(ws,k),x,y,dx,dy)
    S=[]; sx,sy=0,0
    # walls: (N, px,py,hx,hy, sx,sy, fixedword incl const walls, grow)
    W=[]
    p=(x,y,dx,dy); s=(4,4)   # start shift per double lap
    for k in (2*m0,2*m0+1):
        for a,b,c in ws:
            if b: W.append([a+b*k,c])
            else: W[-1][1]+=V*a+c
    out=[]
    for N,c in W:
        x,y,hx,hy=p; u=(-4*hy,4*hx)
        q=(x+N*u[0],y+N*u[1],hx,hy)
        e,p=ev(c,*q)
        s2=(s[0]+2*u[0],s[1]+2*u[1])
        out.append(dict(N=N,p=(x,y),h=(hx,hy),s=s,u=u,w=c,e=e,s2=s2)); s=s2
    return out,p,s
def cuts(ws,m0):
    W,p,s=setup(ws,m0)
    assert s==(4,4),s
    r=[]
    for i in (0,1):
        # corner events constraint
        lo=-10**9;hi=10**9
        for w in W:
            cs=[e[i] for e in w['e']]
            if w['s2'][i]==-4: lo=max(lo,max(cs)+1)
            else: assert w['s2'][i]==4; hi=min(hi,min(cs))
        r.append((lo,hi))
    return W,r
def split(w,lo,hi):
    """find a, mid-length, a2 for half walls"""
    i=0 if w['u'][0] else 1; o=1-i; N=w['N']
    E,_=ev(V,*w['p'],*w['h'])
    if not all(okc(lo[o],hi[o],e[o],w['s'][o]) for e in E): return None
    sm=w['s'][i]+w['u'][i]; assert sm==0
    for md in (0,1,2,3):
        for a in range(1,N-md):
            b=N-md-a; 
            c1=[e[i] for e in E]
            if not all(okr(lo[i],hi[i],c,w['s'][i],w['u'][i],a) for c in c1): continue
            Em,_=ev(V*md,w['p'][0]+a*w['u'][0],w['p'][1]+a*w['u'][1],*w['h'])
            if not all(okc(lo[i],hi[i],e[i],0) and okc(lo[o],hi[o],e[o],w['s'][o]) for e in Em): continue
            c2=[c+(a+md)*w['u'][i] for c in c1]
            if all(okr(lo[i],hi[i],c,0,w['u'][i],b) for c in c2): return a,md,b
    return None
def find(ws,m0):
    W,r=cuts(ws,m0)
    sols=[]
    for lx in range(r[0][0],r[0][1]-7):
        for hx in range(lx+8,r[0][1]+1):
            q=None
            for ly in range(r[1][0],r[1][1]-7):
                for hy in range(ly+8,r[1][1]+1):
                    sp=[]
                    for w in W:
                        z=split(w,(lx,ly),(hx,hy))
                        if z is None: break
                        sp.append(z)
                    else: return (lx,hx,ly,hy),sp
    return None
