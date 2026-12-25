# python3 shape.py xcxxcxxcxxcx 1,2   (x convex, c concave; the first wall must be a growing one)
# words, simulator, and a small search: find closed spirals for a cyclic corner string (x convex, c concave) with 4 growing walls
import sys,os,itertools
V="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
R=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','boards','')
def board(n):
    L=open(R+n+'.txt').read().split('\n'); r,c,h=map(int,L[0].split())
    assert h==0
    return sorted((j-c,r-i) for i,l in enumerate(L[1:]) for j,ch in enumerate(l) if ch=='X')
def words(n): return [(int(a),int(b),c) for a,b,c in (l.split() for l in open(R+n+'.words'))]
def lap(ws,k): return ''.join(V*(a+b*k)+c for a,b,c in ws)
def ev(w,x,y,dx,dy):
    E=[]
    for b in w:
        E.append((x,y,b=='L'))
        dx,dy=(-dy,dx) if b=='L' else (dy,-dx)
        x+=dx;y+=dy
    return E,(x,y,dx,dy)
A="RRRLRLLLLRRRRLRRRRLRLLRRRRLLRLRLRLRLRLRRLRRLLLLRRLLLLRRLRRRRLRRRRLLLLRLRRLLRLRRLLLLRRLLLLRRLRRRRLRLRRLLRLRLLRRRRLLRLLRRRRLLRRRRLLRLRRRRLRLLLLRRR"
r="RLRRLRRRRLLLLRLRRRRLRRRRLLLLRL"
B0="RRRRLRLLRRLRLLRRLLLLRRLLRLRRRRLRLLRRLLRRLRLLRRRRLLRLRRLLRLRRRRLLLLRLR"
C="LLLLRRRRLRLLLLRLRRRRLLLLRLR"
Q="LRRLRRRRLLLLRLRRRRLRRRRLLLLRLR"
def K(j): return A+r*j+B0
def fin(w,h): 
    x=y=0;dx,dy=h
    for b in w:
        dx,dy=(-dy,dx) if b=='L' else (dy,-dx)
        x+=dx;y+=dy
    return x,y,(dx,dy)
FK={(j,h):fin(K(j),h) for j in range(3,7) for h in((0,1),(-1,0),(0,-1),(1,0))}
FC={(j,h):fin(Q*j+C,h) for j in range(3) for h in((0,1),(-1,0),(0,-1),(1,0))}
def cl(shape,js,ns):
    x=y=0;h=(0,1)
    for s,j,n in zip(shape,js,ns):
        x+=-4*h[1]*n;y+=4*h[0]*n
        a,b,h=(FK if s=='x' else FC)[j,h]; x+=a;y+=b
    return x,y,h
def first(ws,K_):
    col={};new=[];x=y=0;dx,dy=0,1;f={}
    for k in range(K_):
        e,(x,y,dx,dy)=ev(lap(ws,k),x,y,dx,dy); q=0
        for a,b,c in e:
            if (a,b) in col:
                if col[a,b]==c: return None
            else: f[a,b]=c; q+=c
            col[a,b]=c
        new.append(q)
    return f,new
def mk(shape,js,ns):
    m=len(shape); g=[int(shape[i]=='x' and shape[i-1]=='x') for i in range(m)]
    return [(n,b,K(j) if s=='x' else Q*j+C) for s,j,n,b in zip(shape,js,ns,g)]
if __name__=='__main__':
    shape=sys.argv[1]; m=len(shape)
    g=[int(shape[i]=='x' and shape[i-1]=='x') for i in range(m)]
    assert sum(g)==4 and g[0]
    best=None
    cw=[int(x) for x in sys.argv[2].split(',')]  # const wall lengths tried
    gw=range(1,14)
    for jj in itertools.product((3,4),repeat=4) if len(sys.argv)>3 else itertools.product((3,4),repeat=shape.count("x")):
        it=iter(jj*3); js=[next(it) if s=='x' else 0 for s in shape]
        for n0 in cw:
            base=[n0 if not b else 0 for b in g]
            x,y,h=cl(shape,js,base); assert h==(0,1)
            if (2-x)%4 or (2-y)%4: continue
            # growing walls: headings
            G=[i for i in range(m) if g[i]]; hh=(0,1); H=[]
            for s in shape: H.append(hh); hh=(-hh[1],hh[0]) if s=='x' else (hh[1],-hh[0])
            for a in gw:
              for b in gw:
                ns=base[:]
                # unknown pairs: walls moving in x and y
                X=[i for i in G if H[i][1]]; Y=[i for i in G if H[i][0]]
                ux=[-H[i][1] for i in X]; uy=[H[i][0] for i in Y]
                ns[X[0]]=a; ns[Y[0]]=b
                rx=(2-x)//4-ux[0]*a; ry=(2-y)//4-uy[0]*b
                ns[X[1]]=rx*ux[1]; ns[Y[1]]=ry*uy[1]
                if min(ns)<1 or max(ns)>40: continue
                if best and sum(ns)>best[0]+1: continue
                z=first(mk(shape,js,ns),2)
                if z is None: continue
                z=first(mk(shape,js,ns),10)
                if z is None or any(z[1][-3:]): continue
                B=[p for p,c in z[0].items() if c]; xs=[p[0] for p in B];ys=[p[1] for p in B]
                q=(sum(ns),len(B),js,ns,(min(xs),max(xs),min(ys),max(ys)))
                if best is None or q[:2]<best[:2]: best=q; print(shape,q,flush=True)
    print('best',best)
