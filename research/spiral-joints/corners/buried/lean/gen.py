"""Writes JointChainWords.lean, JointChainData*.lean, JointChainCheck*.lean, JointChainCompare.lean (repository root).

    PYTHONUTF8=1 python gen.py OUTPUT_DIRECTORY

Nothing here has to be trusted: Lean checks the output. The steps are
  1. build a closed spiral with n = 3, 2, 1, 0 pairs of joints and cut every lap into words (`mk`, `tokens`);
  2. cut the straight walls at five lines, so that whole periods can be inserted there (`cutitems`);
  3. mark the squares to which the ant never returns until every block fits the next one (`dead`);
  4. write the data.
"""
import sys,os
TO=os.path.join(os.path.abspath(sys.argv[1] if len(sys.argv)>1 else '.'),'')
HERE=os.path.dirname(os.path.abspath(__file__)); BUR=os.path.dirname(HERE)
sys.argv=['x','out.txt']; __file__=os.path.join(BUR,'closed_chain.py')
exec(open(__file__,encoding='utf8').read().split("if __name__ == '__main__':")[0])
OUT=TO
_b,_i,_r=base,i,r
def X(k): return _b[:_i]+_r*k+_b[_i:]
XW={k:X(k) for k in range(8)}
def mk(npairs,tin,tail,sides,ks,K=10,extras=True,ST=0):
    """block starts at lap 0 with joints at 30,68 (+64i). returns board, ns, planned laps"""
    js=[b+64*i+ST for i in range(npairs) for b in (30,68)]
    X5=[X(a) for a in ks]; ns=[tin,tail]+list(sides)      # ns[1] total V count of the out wall
    r=solve([S[0],J[0]*len(js)+X5[0]]+X5[1:],None,ns)
    if r is None: return 'mod4'
    dx,dy,o,adv=r
    for ax,d in ((0,dx),(1,dy)):
        for u in range(4):
            a=adv[u][ax]//4
            if a and a*d>0: ns[next(i for i in range(6) if o[i]==u and GROW[i])]+=abs(d);break
    try: ls=[lap(m,X5,ns,js) for m in range(K)]
    except AssertionError: return 'fit'
    f,e=paint(ls)
    if f is None: return 'clash'
    if any(e[-2:]): return 'white'
    B={(x+4*tin,y) for (x,y),c in f.items() if c=='L'}   # corner of lap 0 at the origin
    if extras: B|={(x+64*i+ST,y+64*i+ST) for i in range(npairs) for x,y in ((19,28),(19,32),(51,64),(54,67))}
    return B,ns,(4*tin,0,0)
def simlaps(B,ant,n,notchlen=None):
    """simulate; yields list of steps (x,y,b); lap cut by V-aligned plan not used"""
    g=set(B);x,y,h=ant;out=[]
    for _ in range(n):
        b=(x,y) in g
        out.append((x,y,b)); (g.discard if b else g.add)((x,y)); h=(h+(3 if b else 1))%4;x+=D[h][0];y+=D[h][1]
    return out,g,(x,y,h)

# ---- laps
def fw(w): return ''.join(w)
def getlaps(B,ns,ant,nl,ks,n0,m0=0):
    """simulate nl laps using the lap plan for the outer walls; return per lap list of pieces [(kind,word,count)]"""
    X5=[X(a) for a in ks]; g=set(B); x,y,h=ant; laps=[]
    js=[b+64*i for i in range(n0) for b in (30,68)]
    for m in range(nl):
        # run until the tail part: simulate by plan of last part = X5... ; read turns freely, stop when lap length determined by pattern matching
        w=[];start=(x,y,h)
        tailw=''.join(X5[i]+(V*(ns[i+2]+m0+m) if i<4 else '') for i in range(5)); key=V*3+X5[0]; L=len(tailw); hit=None
        while True:
            b=(x,y) in g; w.append('L' if b else 'R'); (g.discard if b else g.add)((x,y)); h=(h+(3 if b else 1))%4;x+=D[h][0];y+=D[h][1]
            if hit is None:
                if w[-1]==key[-1] and len(w)>=len(key) and fw(w[-len(key):])==key: hit=len(w)
            elif len(w)==hit-len(X5[0])+L: break
            if len(w)>200000: raise Exception('lost lap %d'%m)
        w=fw(w); assert w.endswith(tailw),m
        a=0
        while w.startswith(V,a): a+=32
        head=w[:hit-len(X5[0])]; laps.append((start,head,tailw))
    return laps,g,(x,y,h)

# ---- pieces of a lap
ks=(3,3,4,4,3); TIN=6; SIDE=6
ST=40; BIG=False; S5=12; S2=6
def base(n,tail,side=SIDE,tin=TIN):
    res=mk(n,tin,tail+(ST+3)//4 if BIG else tail,[S2,side,side,S5],ks,ST=ST); assert not isinstance(res,str),res; return res
def pieces(L,ns):
    """per lap: list of (name, start x,y,h, word, unit?, count) straight walls as (V,count)"""
    out=[]
    for m,((x,y,h),head,tailw) in enumerate(L):
        it=[]
        def add(nm,w,cnt):
            nonlocal x,y,h
            if cnt==0 or not w: return
            it.append((nm,x,y,h,w,cnt)); 
            _,x1,y1,h1=walk(w,x,y,h)
            if cnt>1: assert h1==h
            x,y,h=x+(x1-x)*cnt,y+(y1-y)*cnt,h1
        a=0
        while head.startswith(V,32*a): a+=1
        # trailing V
        rest=head[32*a:]; e=0
        while rest.endswith(V): rest=rest[:-32]; e+=1
        add('in',V,a); add('core',rest,1); add('tail',V,e)
        for i in range(5):
            add('K',X(ks[i]),1)
            if i<4: add('w%d'%(i+2),V,ns[i+2]+m)
        out.append(it)
    return out

# ---- blocks that begin in the settled part of a run
DV={0:(-4,0),1:(0,4),2:(4,0),3:(0,-4)}
SH=8+ST//2
def tokens(n,tail,nlaps):
    """block starts at lap SH of a start with ST extra squares before the first joint; frame: corner of the first lap at the origin"""
    global BIG
    BIG=True; B0,ns0,ant=base(n,tail); BIG=False
    X5=[XW[k] for k in ks]; fut=32*n+16; key=('H',n,tail,ST,tuple(ns0)); 
    L0,_,_=getlaps(B0,ns0,ant,SH+fut,ks,n); cutv=ns0[1]-tail
    ns=[ns0[0],tail,ns0[2],ns0[3]-cutv,ns0[4],ns0[5]]
    heads=[]
    for q in L0[SH:]:
        hd=q[1]; assert hd.endswith(V*cutv); heads.append(hd[:-32*cutv])
    ls=[hd+''.join(X5[q]+(V*(ns[q+2]+m) if q<4 else '') for q in range(5)) for m,hd in enumerate(heads)]
    f,e0=paint(ls); assert f is not None,'paint'
    B={(x+ant[0],y) for (x,y),c in f.items() if c=='L'}|{(x+64*q-16,y+64*q-16) for q in range(n) for x,y in ((19,28),(19,32),(51,64),(54,67))}
    L,g,e=getlaps(B,ns,ant,nlaps,ks,n); laps=[]
    assert [q[1] for q in L]==heads[:nlaps]
    js=[b+64*q-16 for q in range(n) for b in (30,68)]
    for m,((x,y,h),head,tailw) in enumerate(L):
        a=0
        while head.startswith(V,32*a): a+=1
        # planned tokens on the out wall, from the top down
        _,xe,ye,he=walk(head,x,y,h); t=m%2; toks=[]; row=ye; rem=[b-2*t for b in js]; w=head[32*a:]
        while True:
            if rem and row==rem[-1]+6 and w.endswith(J[t]): toks.append(J[t]); w=w[:-len(J[t])]; row-=6; rem.pop()
            elif w.endswith(V) and not (rem and row<rem[-1]+6): toks.append(V); w=w[:-32]; row-=4
            else: break
        # V directly after the core may belong to it; fine
        it=[('in',V,a)]+core_split(w)
        for z in reversed(toks):
            if z==V and it[-1][1]==V and it[-1][0]=='o': it[-1]=('o',V,it[-1][2]+1)
            else: it.append(('o',z,1))
        for i5 in range(5):
            it.append(('K',XW[ks[i5]],1))
            if i5<4: it.append(('w%d'%(i5+2),V,ns[i5+2]+m))
        out=[]
        for nm,z,c in it:
            if c==0 or not z: continue
            out.append([nm,x,y,h,z,c]); _,x1,y1,h1=walk(z,x,y,h); x+= (x1-x)*c; y+=(y1-y)*c; h=h1
        laps.append(out)
    return B,ns,ant,laps,g,e
def core_split(w):
    """split the excursion along the inner track: out 24 turns / 4 columns, back 164 turns / 8 columns"""
    if len(w)<2000: return [('core',w,1)]
    out=[]; pos=0
    for p,nm in ((24,'s'),(164,'r')):
        best=(0,0); q=pos
        while q+p<len(w):
            j=q
            while j+p<len(w) and w[j]==w[j+p]: j+=1
            k=(j-q)//p+1
            if (k-1)*p>best[0]: best=((k-1)*p,q,k)
            q=max(j-p+1,q+1)
        _,q,k=best; assert k>=3; out+=[('core',w[pos:q],1),(nm,w[q:q+p],k)]; pos=q+p*k
    return out+[('core',w[pos:],1)]
def ext(w,x,y,h,ax):
    q=[p[ax] for p in walk(w,x,y,h)[0]]; return min(q),max(q)

def free(laps,ax):
    f=sorted(ext(w,x,y,h,ax) for l in laps for nm,x,y,h,w,c in l if w!=V); r=[];hi=f[0][1]
    for a,b in f:
        if a>hi+1: r.append((hi+1,a-1))
        hi=max(hi,b)
    return f[0][0],r,hi

# ---- cuts
S5=9; S2=19; TAIL={3:46,2:33,1:20,0:7}; NL={3:32,2:32,1:32,0:4}
CX=-77; CX2=-30; C1=-28; C2=137; C3={3:220,2:156,1:92,0:28}      # cuts, to be tuned
def yc(n): return [(C1,4,1),(C2,64,2),(C3[n],4,3)] if n==3 else [(C1,4,1),(C3[n],4,3)]
def split(it,ax,c,p,tag):
    """split a straight wall item crossing the cut: before / crossing / after"""
    nm,x,y,h,w,k,t=it; d=walk(w,0,0,h)[1:3]; u=d[ax]; lo,hi=ext(w,x,y,h,ax); s=1 if u>0 else -1
    assert w==V and t==0 and abs(u)==4
    cop=[(lo+u*j,hi+u*j) for j in range(k)]
    touch=[j for j,(a,b) in enumerate(cop) if not (b<c-p or a>=c)]
    return touch,cop
def cutitems(lap,n):
    items=[tuple(z)+(0,) for z in lap]
    def rep(items,ax,c,p,tag):
        out=[]; q=0
        while q<len(items):
            it=items[q]; nm,x,y,h,w,k,t=it; d=walk(w,0,0,h)[1:3]
            mult=[ext(w,x+d[0]*j,y+d[1]*j,h,ax) for j in range(k)]
            if all(b<c-p or a>=c for a,b in mult): out.append(it); q+=1; continue
            assert t==0,('item in two cuts',it[:4],tag)
            assert h==(1+0)*0+h
            if p in (4,8):
                u=d[ax]; assert (w==V or nm in 'sr') and u!=0 and p%abs(u)==0,('fixed word in strip',nm,x,y,h,len(w),mult[0],c)
                mu=p//abs(u); found=None
                for K in range(2,6):
                    for j0 in range(k-K*mu,-1,-1):
                        lo=min(a for a,_ in mult[j0:j0+mu]); hi=max(b for _,b in mult[j0:j0+mu])
                        ok=(hi<c and c<=lo+p*K) if u>0 else (lo>=c-p and hi-p*K<c-p)
                        if ok and all(b<c-p or a>=c for a,b in mult[:j0]+mult[j0+K*mu:]): found=(j0,K); break
                    if found: break
                assert found,('no K',nm,mult,c)
                j0,K=found
                if j0: out.append((nm,x,y,h,w,j0,0))
                out.append((nm,x+d[0]*j0,y+d[1]*j0,h,w*mu,K,tag)); j0+=K*mu
                if k-j0: out.append((nm,x+d[0]*j0,y+d[1]*j0,h,w,k-j0,0))
                q+=1; continue
            # p==64: flatten run of straight items to atoms, choose start
            assert w!=V or d[ax]!=0
            ss=1 if d[ax]>0 else -1; q0=q
            while q0>0 and items[q0-1][3]==h and items[q0-1][6]==0 and items[q0-1][0] in('o','w3'): q0-=1; out.pop()
            q1=q
            while q1<len(items) and items[q1][3]==h and items[q1][6]==0 and items[q1][0] in('o','w3'): q1+=1
            atoms=[]
            for z in items[q0:q1]:
                dd=walk(z[4],0,0,h)[1:3]
                for j in range(z[5]): atoms.append((z[1]+dd[0]*j,z[2]+dd[1]*j,z[4],ext(z[4],z[1]+dd[0]*j,z[2]+dd[1]*j,h,1)))
            best=None
            for a0 in (range(len(atoms)) if ss>0 else range(len(atoms)-1,-1,-1)):
                a1=a0; word=''
                while a1<len(atoms) and abs(atoms[a1][1]-atoms[a0][1])<64: word+=atoms[a1][2]; a1+=1
                if a1>=len(atoms) or abs(atoms[a1][1]-atoms[a0][1])!=64: continue
                a2=a1; w2=''
                while a2<len(atoms) and abs(atoms[a2][1]-atoms[a0][1])<128: w2+=atoms[a2][2]; a2+=1
                if w2!=word or not (a2<len(atoms) and abs(atoms[a2][1]-atoms[a0][1])==128): continue
                lo,hi=ext(word,atoms[a0][0],atoms[a0][1],h,1)
                ok=(hi<c and c<=lo+128) if ss>0 else (lo>=c-p and hi-128<c-p)
                if not ok: continue
                bad=[z for z in atoms[:a0]+atoms[a2:] if not (z[3][1]<c-p or z[3][0]>=c)]
                if bad: continue
                best=(a0,a2,word); break
            assert best,('no pattern unit',nm,h,c,len(atoms))
            a0,a2,word=best
            def push(L):
                for X0,Y0,z,_ in L:
                    if out and out[-1][0]==nm+'_' and out[-1][4]==z==V and out[-1][6]==0 and pushed[0]: out[-1]=out[-1][:5]+(out[-1][5]+1,0)
                    else: out.append((nm+'_',X0,Y0,h,z,1,0)); pushed[0]=True
            pushed=[False]; push(atoms[:a0]); out.append((nm,atoms[a0][0],atoms[a0][1],h,word,2,tag)); pushed=[False]; push(atoms[a2:]); q=q1
        return out
    for c,p,tag in yc(n): items=rep(items,1,c,p,tag)
    items=rep(items,0,CX,4,4); return rep(items,0,CX2,8,5)

# ---- squares that are never visited again
import numpy as np
LO,HI=-480,620; Z=np.arange(LO,HI)
def g(c,p,k,y): return np.where(y<c,y,np.where(y>=c+k*p,y-k*p,c-p+(y-c)%p))
def Gy(n,k1,k2,k3,y):
    # new -> base: remove lowest insertion first
    y=g(C1,4,k1,y)
    if n==3: y=g(C2,64,k2,y)
    return g(C3[n],4,k3,y)
def Gx(kx,kz,x): return g(CX2,8,kz,g(CX,4,kx,x))
def arr(S):
    A=np.zeros((HI-LO,HI-LO),bool)
    for x,y in S: A[x-LO,y-LO]=True
    return A
def pull(A,fx,fy):
    ok=(fx>=LO)&(fx<HI); ok2=(fy>=LO)&(fy<HI); fx=np.clip(fx,LO,HI-1)-LO; fy=np.clip(fy,LO,HI-1)-LO
    return A[np.ix_(fx,fy)]&np.outer(ok,ok2)
P0=[(3,12),(3,16),(35,48),(38,51)]
def E(i,s=(0,0)): return [(x+64*i+s[0],y+64*i+s[1]) for x,y in P0]
DD={}
for n in (3,2,1,0):
    B,ns,ant,laps,gg,e=tokens(n,TAIL[n],NL[n])
    vis=set(); 
    for l in laps:
        for nm,x,y,h,w,c in l:
            pts,x1,y1,_=walk(w,x,y,h)
            for j in range(c): vis|={(a+(x1-x)*j,b+(y1-y)*j) for a,b in pts}
    ext_later={q for i in range(1,n) for q in E(i)}
    assert not vis&ext_later
    assert max(q[0] for q in vis)<131
    DD[n]=dict(B0=arr(B-ext_later),End=arr(set(gg)-ext_later),vis=arr(vis),B=B,ant=ant,e=e,ns=ns,laps=laps)
    print(n,ns,'ant',ant,'end',e,'black',len(B),'visited',len(vis))
TR=[(3,3,1),(3,2,0),(2,1,0),(1,0,0),(0,0,0)]
dead={n:np.zeros((HI-LO,HI-LO),bool) for n in DD}
def sides(n,n2,j):
    s=64 if n>0 else 8; a,b,a1,a2=(32,16,16,8) if n>0 else (4,0,2,1)
    fx,fy=Gx(0,0,Z),Gy(n,0,j,0,Z); hx,hy=Gx(a1,a2,Z+s),Gy(n2,a,0,b,Z+s)
    if n==0: fy,hy=Gy(0,0,0,2,Z),Gy(0,4,0,2,Z+s)   # the line y2 stays, so two periods remain inserted
    np_=n+j if n==3 else n
    LE=arr([q for i in range(1,np_) for q in E(i)]); RE=arr([(x-s+4*a,y-s+4*a) for i in range(1,np_-1) for x,y in E(i)])
    L=pull(DD[n]['End'],fx,fy)|LE; Rr=pull(DD[n2]['B0'],hx,hy)|RE
    return fx,fy,hx,hy,L,Rr
chg=True; it=0
while chg:
    chg=False; it+=1
    for n,n2,j in TR:
        fx,fy,hx,hy,L,Rr=sides(n,n2,j)
        bad=(L!=Rr)|pull(dead[n],fx,fy); ii=np.argwhere(bad)
        for u,v in ii:
            x,y=hx[u],hy[v]
            if not (LO<=x<HI and LO<=y<HI): print('OUTSIDE',n,n2,Z[u],Z[v]); continue
            if not dead[n2][x-LO,y-LO]: dead[n2][x-LO,y-LO]=True; chg=True
    print('round',it,{n:int(dead[n].sum()) for n in dead},'dead and visited',{n:int((dead[n]&DD[n]['vis']).sum()) for n in dead}); 
    if it>60: break

# ---- output
P1=[(x+64,y+64) for x,y in P0]
def ix(x,y): assert -184<=x<104 and -144<=y<336,(x,y); return (y+144)*288+x+184
def packset(S):
    v=0
    for x,y in S: v|=1<<(ix(x,y)+64)
    return v
def setof(A): return [(int(a)+LO,int(b)+LO) for a,b in np.argwhere(A)]
def lst(w): return '['+','.join(w)+']'
HN={0:(0,1),1:(1,0),2:(0,-1),3:(-1,0)}
CLN=('.below','.above','.up','.down')
def cls(c,p,s,u,N,lo,hi):
    if s+hi<c-p and s+(N-1)*u+hi<c-p: return 0
    if c<=s+lo and c<=s+(N-1)*u+lo: return 1
    if u==p and s+hi<c and c<=s+lo+N*p: return 2
    if u==-p and c-p<=s+lo and s+hi-N*p<c-p: return 3
    raise AssertionError((c,p,s,u,N,lo,hi))
def fam(n): return (CX,CX2,C1,C2,64,C3[n]) if n==3 else (CX,CX2,C1,C3[n],4,1000)
words_={}; order=[]
def wd(w,h):
    if (w,h) not in words_:
        words_[(w,h)]='W%d'%len(words_); order.append((w,h))
    return words_[(w,h)]
FILES={}
for n in (3,2,1,0):
    d=DD[n]; F=fam(n); x1,x2,y1,y2,p2,y3=F; B0=setof(d['B0']); N0=packset(B0); M=packset(setof(dead[n])+(P1 if n>=2 else []))
    N=N0; Lines=[]; ck=[]; x,y,h=d['ant']; pp=ix(x,y); dd={0:0,1:1,2:2,3:3}[h]; ck.append((N,pp,dd)); steps=[]
    for m,l in enumerate(d['laps']):
        its=cutitems(l,n); rows=[]; cnt=0
        for nm,X0,Y0,hh,w,c,t in its:
            _,ux,uy,h1=walk(w,0,0,hh); a,b=ext(w,0,0,hh,0),ext(w,0,0,hh,1)
            c5=[cls(x1,4,X0,ux,c,*a),cls(x2,8,X0,ux,c,*a),cls(y1,4,Y0,uy,c,*b),cls(y2,p2,Y0,uy,c,*b),cls(y3,4,Y0,uy,c,*b)]
            rows.append('⟨%s, %d, %d, %d, %s⟩'%(wd(w,hh),X0,Y0,c,', '.join(CLN[q] for q in c5)))
            W=w*c; cnt+=len(W); DXY=((0,1),(1,0),(0,-1),(-1,0))
            for ch in W:
                bitv=N>>(pp+64)&1; assert (ch=='L')==bool(bitv) and not M>>(pp+64)&1
                N^=(1<<(pp+64))^(pp%65536); dd=(dd+(3 if bitv else 1))%4; pp+=(288,1,-288,-1)[dd]
        Lines.append(rows); ck.append((N,pp,dd)); steps.append(cnt)
    assert packset(setof(d['End']))>>64==N>>64,'end board'
    FILES[n]=dict(Dd=packset(setof(dead[n])),F=F,N0=N0,M=M,ck=ck,rows=Lines,steps=steps,start=d['ant'],end=d['e'])
    print(n,'words so far',len(words_),'steps',sum(steps),max(steps))
def hexs(v): return hex(v)
if True:
    o=['import JointChainRun','/- Generated by research/spiral-joints/corners/buried/lean/gen.py: the turn words. -/','namespace JointChain','open Langton']
    for q,(w,h) in enumerate(order):
        _,ux,uy,h1=walk(w,0,0,h); a,b=ext(w,0,0,h,0),ext(w,0,0,h,1); k=next((k for k in range(q) if order[k][0]==w),None)
        z='W%d.w'%k if k is not None else lst(w)
        o.append('def W%d : Wd := ⟨%s, %s⟩'%(q,z,', '.join(str(t) for t in (*HN[h],ux,uy,*HN[h1],*a,*b))))
    o.append('end JointChain\n'); open(OUT+'JointChainWords.lean','w',encoding='utf8',newline='\n').write('\n'.join(o))
    for n in (3,2,1,0):
        f=FILES[n]; o=['import JointChainWords','/- Generated: the pieces of every lap and the boards between the laps, %d pairs of joints. -/'%n,'namespace JointChain.P%d'%n,'open JointChain']
        o.append('def F : Fam := ⟨%s⟩'%', '.join(map(str,f['F']))); o.append('/-- squares that must not be visited -/\ndef M : Nat := '+hexs(f['M'])); o.append('/-- squares to which the ant never returns -/\ndef D : Nat := '+hexs(f['Dd']))
        for m,r_ in enumerate(f['rows']): o.append('def L%d : List It := [\n  %s]'%(m,',\n  '.join(r_)))
        for m,(N,pp,dd) in enumerate(f['ck']): o.append('def B%d : Nat := %s'%(m,hexs(N)))
        o.append('end JointChain.P%d\n'%n); open(OUT+'JointChainData%d.lean'%n,'w',encoding='utf8',newline='\n').write('\n'.join(o))

    for n in (3,2,1,0):
        f=FILES[n]; nl=len(f['rows']); e=f['end']
        def q(m): return '(%d, %d, 0, 1)'%(24+2*m,2*m)
        o=['import JointChainData%d'%n]+(['import JointChainCheck%d -- only to build one after the other'%(n-1)] if n else [])+['/- Generated: kernel checks of every lap, %d pairs of joints. -/'%n,'set_option maxRecDepth 100000','set_option Elab.async false -- one kernel check at a time, to bound the memory','namespace JointChain.P%d'%n,'open JointChain']
        for m in range(nl):
            a,b=f['ck'][m],f['ck'][m+1]
            o.append('theorem lap%d : Good F M L%d %s %s B%d %d %d B%d %d %d :=\n  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)'%(m,m,q(m),q(m+1),m,a[1],a[2],m+1,b[1],b[2]))
        o.append('/-- the pieces of all %d laps -/\ndef all : List It := '%nl+' ++ ('.join('L%d'%m for m in range(nl))+')'*(nl-1))
        o.append('theorem good : Good F M all (24, 0, 0, 1) %s B0 41680 0 B%d %d %d :=\n  '%(q(nl),nl,f['ck'][nl][1],f['ck'][nl][2])+' '.join('(lap%d.append'%m if m else 'lap0.append' for m in range(nl-1))+' lap%d'%(nl-1)+')'*(nl-2))
        o.append('end JointChain.P%d\n'%n); open(OUT+'JointChainCheck%d.lean'%n,'w',encoding='utf8',newline='\n').write('\n'.join(o))

HDR='''import JointChainCheck3 -- only to build one after the other
import JointChainData0
import JointChainData1
import JointChainData2
import JointChainData3
/-
The finite comparisons between the board after a block of laps and the first board of the next family,
one theorem for 26 columns. See `JointChainNext`. Core library only, no `native_decide`.
-/
set_option maxRecDepth 100000
set_option Elab.async false -- one kernel check at a time, to bound the memory
namespace JointChain
def KA : Par := ⟨16, 8, 32, 0, 16⟩
def KB : Par := ⟨16, 8, 32, 16, 0⟩
def KC : Par := ⟨2, 1, 4, 2, 0⟩
def cmp (D N D' N' : Nat) (hp : Bool) (ly : Int → Int) (F' : Fam) (K0 : Par) (s : Int) (i : Nat) : Bool :=
  strip D N D' N' hp ly (fun a => GX F' K0 (a + s)) (fun b => GY F' K0 (b + s)) i
'''
T=[('33','P3.D P3.B32 P3.D P3.B0 true (g 137 64 1) P3.F KA 64'),('32','P3.D P3.B32 P2.D P2.B0 true id P2.F KB 64'),
   ('21','P2.D P2.B32 P1.D P1.B0 true id P1.F KB 64'),('10','P1.D P1.B32 P0.D P0.B0 false id P0.F KB 64'),
   ('00','P0.D P0.B4 P0.D P0.B0 false (g 28 4 2) P0.F KC 8')]
o=HDR
for n,t in T:
    for i in range(16): o+='theorem c%s_%d : cmp %s %d = true := by decide +kernel\n'%(n,i,t,i)
    o+='theorem c%s : ∀ i, i < 16 → cmp %s i = true\n'%(n,t)+''.join('  | %d, _ => c%s_%d\n'%(i,n,i) for i in range(16))+'  | n + 16, h => absurd h (by omega)\n'
open(OUT+'JointChainCompare.lean','w',encoding='utf8',newline='\n').write(o+'end JointChain\n')
