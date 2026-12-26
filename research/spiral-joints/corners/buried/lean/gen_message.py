"""Writes JointMessageWords, JointMessageData*, JointMessageCheck*, JointMessageCompare (.lean, repository root).

    PYTHONUTF8=1 python gen_message.py OUTPUT_DIRECTORY

Nothing here has to be trusted: Lean checks the output. Three blocks of laps are cut into words with the functions of
gen.py: `E` (32 laps, the corner uses up one pair of joints), `W` and `Z` (4 laps, regular). The wall above the corner is
clean in all of them. Pairs of joints higher up are put in by the proof, not by this program.
"""
import sys,os
HERE=os.path.dirname(os.path.abspath(__file__)); TO=os.path.abspath(sys.argv[1] if len(sys.argv)>1 else '.')
src=open(os.path.join(HERE,'gen.py'),encoding='utf8').read().split('# ---- squares that are never visited again')[0]
R0=22                                   # row of the lower joint of the pair used up in `E`, seen from the corner
src=src.replace('SH=8+ST//2','SH=4+ST//2').replace('y+64*q-16)','y+64*q-8)').replace('(x+64*q-16,','(x+64*q-8,').replace('b+64*q-16 for','b+64*q-8 for')
src=src.replace('if len(w)<2000','if len(w)<1500')
src=src.replace('ST=40;','ST=48;')
argv=sys.argv; sys.argv=['x',TO]; __file__=os.path.join(HERE,'gen.py'); exec(src)
import numpy as np
CX,CX2,C1=-77,-30,-28
FAM={'E':dict(n=1,tail=44,laps=32,y2=156,y3=176),'W':dict(n=0,tail=31,laps=4,y2=92,y3=112),'Z':dict(n=0,tail=31,laps=4,y2=112,y3=1000)}
def cut(lap,y2,y3):
    items=[tuple(z)+(0,) for z in lap]
    def rep(items,ax,c,p,tag):
        out=[]
        for it in items:
            nm,x,y,h,w,k,t=it; d=walk(w,0,0,h)[1:3]; mult=[ext(w,x+d[0]*j,y+d[1]*j,h,ax) for j in range(k)]
            if all(b<c-p or a>=c for a,b in mult): out.append(it); continue
            assert t==0,('item in two cuts',it[:4],tag)
            u=d[ax]; assert (w==V or nm in 'sr') and u!=0 and p%abs(u)==0,('fixed word at a line',nm,x,y,h,len(w),c)
            mu=p//abs(u); found=None
            rng=[(0,K) for K in range(2,k+1)][::-1] if tag==2 and u>0 else [(j0,K) for K in range(2,6) for j0 in range(k-K*mu,-1,-1)]
            for j0,K in rng:
                lo=min(a for a,_ in mult[j0:j0+mu]); hi=max(b for _,b in mult[j0:j0+mu])
                ok=(hi<c and c<=lo+p*K) if u>0 else (lo>=c-p and hi-p*K<c-p)
                if ok and all(b<c-p or a>=c for a,b in mult[:j0]+mult[j0+K*mu:]): found=(j0,K); break
            assert found,('no K',nm,c)
            j0,K=found
            if j0: out.append((nm,x,y,h,w,j0,0))
            out.append((nm,x+d[0]*j0,y+d[1]*j0,h,w*mu,K,tag)); j0+=K*mu
            if k-j0: out.append((nm,x+d[0]*j0,y+d[1]*j0,h,w,k-j0,0))
        return out
    for a in ((1,C1,4,1),(1,y3,4,3),(1,y2,4,2),(0,CX,4,4),(0,CX2,8,5)): items=rep(items,*a)
    return items
# ---- the wall pattern around a pair of joints: rows -2..41, columns u relative to `sX`
def SEG(t): return V+J[t]+V*8+J[t]+V
X0=None
DD={}
for f,q in FAM.items():
    B,ns,ant,laps,g,e=tokens(q['n'],q['tail'],q['laps'])
    laps=[cut(l,q['y2'],q['y3']) for l in laps]
    vis=set()
    for l in laps:
        for nm,x,y,h,w,c,t in l:
            P,x1,y1,_=walk(w,x,y,h)
            for j in range(c): vis|={(a+(x1-x)*j,b+(y1-y)*j) for a,b in P}
    ups=[[(z[1],z[2],z[5]) for z in l if z[6]==2 and walk(z[4],0,0,z[3])[2]>0] for l in laps]
    print(f,'walls',ns,'ant',ant,'end',e,'black',len(B),'visited',len(vis),'x',min(a for a,_ in vis),max(a for a,_ in vis),'y',min(b for _,b in vis),max(b for _,b in vis))
    print('  up items',ups); assert all(len(u)==1 for u in ups)
    DD[f]=dict(q,B=B,End=set(g),ant=ant,e=e,laps=laps,vis=vis,ups=[u[0] for u in ups])
# ---- squares that are never visited again
LO,HI=-480,620; Z=np.arange(LO,HI)
def g(c,p,k,y): return np.where(y<c,y,np.where(y>=c+k*p,y-k*p,c-p+(y-c)%p))
def Gx(k1,k2,x): return g(CX2,8,k2,g(CX,4,k1,x))
def Gy(f,k1,k2,k3,y): return g(FAM[f]['y3'],4,k3,g(FAM[f]['y2'],4,k2,g(C1,4,k1,y)))
def arr(S):
    A=np.zeros((HI-LO,HI-LO),bool)
    for x,y in S: A[x-LO,y-LO]=True
    return A
def pull(A,fx,fy):
    ok=(fx>=LO)&(fx<HI); ok2=(fy>=LO)&(fy<HI); fx=np.clip(fx,LO,HI-1)-LO; fy=np.clip(fy,LO,HI-1)-LO
    return A[np.ix_(fx,fy)]&np.outer(ok,ok2)
CHI=-77                                  # the pattern of a pair is used in the columns >= CHI
EX=[(-11,-2),(-11,2),(21,34),(24,37)]    # extra squares, seen from the lower joint of the pair
EB=DD['E']['B']
# the full pattern, with the trails that nobody reads again: taken from the run before the block E
BIG=True; _B,_ns,_ant=base(1,FAM['E']['tail']); BIG=False
_,_g,_e=getlaps(_B,_ns,_ant,SH,ks,1)
C={(x-2*SH,y-2*SH-R0) for x,y in _g if x-2*SH>=CHI and -2<=y-2*SH-R0<42}-{(x+R0,y) for x,y in EX}
A0={f:arr(d['B']) for f,d in DD.items()}; A1={f:arr(d['End']) for f,d in DD.items()}
# transitions: from, to, row of the pair that enters the new base board (or None)
TR=[('E','E',86,16,0,16),('E','W',None,0,0,16),('W','E',30,18,0,2),('W','W',None,2,0,2),('E','Z',None,0,16,0),('Z','Z',None,2,2,0)]
# from, to, row of the pair that enters the new base board, periods kept at `y2` on the left, inserted at `y2`, `y3` on the right
dead={f:np.zeros((HI-LO,HI-LO),bool) for f in FAM}
def sides(f,f2,r,p,k2,k3):
    s=2*FAM[f]['laps']; a1,a2,b1=s//4,s//8,s//2; _=0
    fx,fy=Z,Gy(f,0,p,0,Z); hx,hy=Gx(a1,a2,Z+s),Gy(f2,b1,k2,k3,Z+s)
    L=pull(A1[f],fx,fy)
    return fx,fy,hx,hy,L,pull(A0[f2],hx,hy)
for x in range(CHI,HI):
    for v in range(-2,42):
        if (((x,v) in C) or (x-R0,v) in EX)!=((x,v+R0) in EB): dead['E'][x-LO,v+R0-LO]=True
print('pattern: black',len(C),'dead in the window of E',int(dead['E'].sum()))
chg=True; it=0
while chg:
    chg=False; it+=1
    for t in TR:
        f,f2,r=t[:3]; fx,fy,hx,hy,L,Rr=sides(*t); bad=(L!=Rr)|pull(dead[f],fx,fy)
        if r is not None: bad[CHI-LO:,r-2-LO:r+42-LO]=False      # there the pattern `C` is known, see below
        for u,v in np.argwhere(bad):
            x,y=hx[u],hy[v]
            if not (LO<=x<HI and LO<=y<HI): print('OUTSIDE',f,f2,Z[u],Z[v]); continue
            if not dead[f2][x-LO,y-LO]: dead[f2][x-LO,y-LO]=True; chg=True
    dv={f:[(int(a)+LO,int(b)+LO) for a,b in np.argwhere(dead[f]&arr(DD[f]['vis']))] for f in FAM}
    print('round',it,{f:int(dead[f].sum()) for f in FAM},'dead and visited',{f:(len(q),q[:4]) for f,q in dv.items()})
    if it>40: break

# ---- output
assert not any(q for q in dv.values())
def ix(x,y): assert -184<=x<104 and -144<=y<336,(x,y); return (y+144)*288+x+184
def packset(S):
    v=0
    for x,y in S: v|=1<<(ix(x,y)+64)
    return v
def setof(A): return [(int(a)+LO,int(b)+LO) for a,b in np.argwhere(A)]
def inwin(S): return [(x,y) for x,y in S if -184<=x<104 and -144<=y<336]
HN={0:(0,1),1:(1,0),2:(0,-1),3:(-1,0)}
CLN=('.below','.above','.up','.down')
def cls(c,p,s,u,N,lo,hi):
    if s+hi<c-p and s+(N-1)*u+hi<c-p: return 0
    if c<=s+lo and c<=s+(N-1)*u+lo: return 1
    if u==p and s+hi<c and c<=s+lo+N*p: return 2
    if u==-p and c-p<=s+lo and s+hi-N*p<c-p: return 3
    raise AssertionError((c,p,s,u,N,lo,hi))
words_={}; order=[]; FILES={}
def wd(w,h):
    if (w,h) not in words_: words_[(w,h)]='U%d'%len(words_); order.append((w,h))
    return words_[(w,h)]
for f,d in DD.items():
    F=(CX,CX2,C1,d['y2'],4,d['y3']); x1,x2,y1,y2,p2,y3=F; D_=setof(dead[f]); out=len(D_)-len(inwin(D_)); assert out==0,('dead outside the window',out)
    N=packset(d['B']); M=packset(D_); x,y,h=d['ant']; pp=ix(x,y); dd={0:0,1:1,2:2,3:3}[h]; ck=[(N,pp,dd)]; Rows=[]; tot=0
    for l in d['laps']:
        rows=[]
        for nm,X0,Y0,hh,w,c,t in l:
            _,ux,uy,h1=walk(w,0,0,hh); a,b=ext(w,0,0,hh,0),ext(w,0,0,hh,1)
            c5=[cls(x1,4,X0,ux,c,*a),cls(x2,8,X0,ux,c,*a),cls(y1,4,Y0,uy,c,*b),cls(y2,p2,Y0,uy,c,*b),cls(y3,4,Y0,uy,c,*b)]
            rows.append('⟨%s, %d, %d, %d, %s⟩'%(wd(w,hh),X0,Y0,c,', '.join(CLN[q] for q in c5)))
            for ch in w*c:
                bitv=N>>(pp+64)&1; assert (ch=='L')==bool(bitv) and not M>>(pp+64)&1
                N^=(1<<(pp+64))^(pp%65536); dd=(dd+(3 if bitv else 1))%4; pp+=(288,1,-288,-1)[dd]; tot+=1
        Rows.append(rows); ck.append((N,pp,dd))
    assert packset(d['End'])>>64==N>>64,'end board'
    FILES[f]=dict(F=F,D=M,ck=ck,rows=Rows,end=d['e'])
    print(f,'words so far',len(words_),'steps',tot,'items',[len(r) for r in Rows][:4],'min top of the wall pass',min(u[1]+4*u[2] for u in d['ups']))
GEN='/- Generated by research/spiral-joints/corners/buried/lean/gen_message.py: %s -/'
def put(name,o): open(os.path.join(TO,name+'.lean'),'w',encoding='utf8',newline='\n').write('\n'.join(o)+'\n')
o=['import JointMessageTheory',GEN%'the turn words, and the pattern of a pair.','namespace JointMessage','open Langton JointChain']
for q,(w,h) in enumerate(order):
    _,ux,uy,h1=walk(w,0,0,h); a,b=ext(w,0,0,h,0),ext(w,0,0,h,1); k=next((k for k in range(q) if order[k][0]==w),None)
    o.append('def U%d : Wd := ⟨%s, %s⟩'%(q,'U%d.w'%k if k is not None else '['+','.join(w)+']',', '.join(str(t) for t in (*HN[h],ux,uy,*HN[h1],*a,*b))))
    if w==V: print('V',h,'U%d'%q)
o+=['/-- the board with the pattern around one pair whose lower joint is in row 22, without its four extra squares -/','def CN : Nat := '+hex(packset([(x,v+R0) for x,v in C])),'end JointMessage']
put('JointMessageWords',o)
OF=['Z','W','E']
for f in OF:
    q=FILES[f]; o=['import JointMessageWords',GEN%('the pieces of every lap and the boards between the laps, block `%s`.'%f),'namespace JointMessage.B%s'%f,'open JointChain']
    o+=['def F : Fam := ⟨%s⟩'%', '.join(map(str,q['F'])),'/-- squares to which the ant never returns -/\ndef D : Nat := '+hex(q['D'])]
    for m,r_ in enumerate(q['rows']): o.append('def L%d : List It := [\n  %s]'%(m,',\n  '.join(r_)))
    for m,c in enumerate(q['ck']): o.append('def N%d : Nat := %s'%(m,hex(c[0])))
    put('JointMessageData'+f,o+['end JointMessage.B%s'%f])
prev=None
for f in OF:
    q=FILES[f]; nl=len(q['rows']); ck=q['ck']
    def Q(m): return '(%d, %d, 0, 1)'%(24+2*m,2*m)
    assert q['end'][:2]==(24+2*nl,2*nl)
    o=['import JointMessageData'+f]+(['import %s -- only to build one after the other'%prev] if prev else [])+[GEN%('kernel checks of every lap, block `%s`.'%f),'set_option maxRecDepth 100000','set_option Elab.async false -- one kernel check at a time, to bound the memory','namespace JointMessage.B%s'%f,'open JointChain']
    for m in range(nl): o.append('theorem lap%d : Good F D L%d %s %s N%d %d %d N%d %d %d :=\n  .of (by decide +kernel) (by decide +kernel) (by decide +kernel)'%(m,m,Q(m),Q(m+1),m,ck[m][1],ck[m][2],m+1,ck[m+1][1],ck[m+1][2]))
    o.append('/-- the pieces of all %d laps -/\ndef all : List It := '%nl+' ++ ('.join('L%d'%m for m in range(nl))+')'*(nl-1))
    o.append('theorem good : Good F D all (24, 0, 0, 1) %s N0 41680 0 N%d %d %d :=\n  '%(Q(nl),nl,ck[nl][1],ck[nl][2])+' '.join('(lap%d.append'%m if m else 'lap0.append' for m in range(nl-1))+' lap%d'%(nl-1)+')'*(nl-2))
    prev='JointMessageCheck'+f; put(prev,o+['end JointMessage.B%s'%f])
o=['import JointMessageCell','import '+prev+' -- only to build one after the other']+['import JointMessageData'+f for f in OF]+['/-','Generated by research/spiral-joints/corners/buried/lean/gen_message.py: the finite comparisons between the board after a','block of laps and the first board of the next block, one theorem for 26 columns. Core library only, no `native_decide`.','-/',
 'set_option maxRecDepth 100000','set_option Elab.async false -- one kernel check at a time, to bound the memory','namespace JointMessage','open JointChain',
 'theorem ent : entb BE.D BE.N0 CN = true := by decide +kernel']
for v in range(44): o.append('theorem pat_%d : patRow CN %d = true := by decide +kernel'%(v,v))
o.append('theorem pat : Pat CN\n'+''.join('  | %d, _ => pat_%d\n'%(v,v) for v in range(44))+'  | n + 44, h => absurd h (by omega)')
for a,b,r,p,k2,k3 in TR:
    n='c%s%s'%(a,b); t="B%s.D B%s.N%d B%s.D B%s.N0 %d %s B%s.F %s %d"%(a,a,len(FILES[a]['rows']),b,b,r or 10000,'(g %d 4 %d)'%(FAM[a]['y2'],p) if p else 'id',b,{(16,0):'KA',(0,16):'KE',(0,2):'KW',(2,0):'KZ'}[(k2,k3)],2*FAM[a]['laps'])
    for i in range(16): o.append('theorem %s_%d : cmpM %s %d = true := by decide +kernel'%(n,i,t,i))
    o.append('theorem %s : ∀ i, i < 16 → cmpM %s i = true\n'%(n,t)+''.join('  | %d, _ => %s_%d\n'%(i,n,i) for i in range(16))+'  | n + 16, h => absurd h (by omega)')
put('JointMessageCompare',o+['end JointMessage'])
