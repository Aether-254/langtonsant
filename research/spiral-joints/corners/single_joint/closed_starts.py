"""Finite L-shaped starts with ONE single 44/76 joint in a constant-length notch wall."""
import os, sys
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'closed'))
sys.path.insert(0, os.getcwd())
exec(open('go.py').read().split('import collections')[0])
import sys
J=["RRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRLRRRRLLLLRLR","RRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLR"]
def laps(cs,ns,side,a0,p,K):
    """side 4: joint on the wall into the notch corner; side 5: on the wall out of it. a0 = V before the joint on lap 0."""
    g=grow(cs); out=[]
    for m in range(K):
        t=(m+p)%2; w=''
        for i,(c,n) in enumerate(zip(cs,ns)):
            n+=m*g[i]
            if i==side:
                sh=2*m-2*t+2*p if side==4 else -2*m-2*t+2*p   # squares: wall start recedes (4) or advances (5)
                assert sh%4==0
                a=a0+sh//4; assert 0<=a<=n,('gone',m,a,n)
                w+=V*a+J[t]+V*(n-a)
            else: w+=V*n
            w+=c
        out.append(w)
    return out
def paint(ls):
    col={};first={};x=y=h=0;news=[]
    for w in ls:
        P,x,y,h=walk(w,x,y,h);b=0
        for c,q in zip(w,P):
            if col.get(q)==c: return None,None
            if q not in col: first[q]=c;b+=c=='L'
            col[q]=c
        news.append(b)
    return first,news
def make(conc,side,p,T=24,K=14):
    for k in sorted(itertools.product(range(3,7),repeat=5),key=sum):
        cs=[X(k[i]) for i in range(4)]+[conc,X(k[4])]
        eff=list(cs); eff[4]=(J[0]+conc) if side==4 else (conc+J[0])
        r=solve(eff,None,[20,20,20,20,T,T])
        if r is None: continue
        dx,dy,o,adv=r; g=grow(cs); ns=[20,20,20,20,T,T]
        for ax,d in((0,dx),(1,dy)):
            for q in range(4):
                a=adv[q][ax]//4
                if a and a*d>0: ns[next(i for i in range(6) if o[i]==q and g[i])]+=abs(d);break
        f,e=paint(laps(cs,ns,side,(T-13 if side==4 else 13),p,K))
        if f is None or any(e[-2:]): continue
        return cs,ns,k,f,e
def tokw(w): return [(n,len(x)) for n,x in toks(w)]
if __name__=='__main__':
    for lab,conc in (('27',C27),('49',C49),('57',Q+C27),('117',Q*3+C27)):
        for side in (4,5):
            for p in (0,1):
                r=make(conc,side,p)
                if r is None: print(lab,side,p,'no start found');continue
                cs,ns,k,f,e=r; B={q for q,c in f.items() if c=='L'}
                xs=[q[0] for q in B]+[0]; ys=[q[1] for q in B]+[0]; x0=min(xs);y1=max(ys)
                rows=[''.join('X' if (x,y) in B else '.' for x in range(x0,max(xs)+1)) for y in range(y1,min(ys)-1,-1)]
                name='J_%s_%s_p%d'%(lab,'in' if side==4 else 'out',p)
                open('../single_joint/'+name+'.txt','w').write('%d %d 0\n'%(y1,-x0)+'\n'.join(rows)+'\n')
                w=sim(B,(0,0,0),1200000); hw=w[-3120:-104]==w[-3016:]
                known={len(c) for c in cs}; tk=tokw(w); odd=[n for _,n in tk if n not in known]
                i=next((i for i,n in enumerate(odd) if n not in(44,76)),len(odd))
                print(name,'black',len(B),'pieces',k,'walls',ns,'white after lap',max([i for i,z in enumerate(e) if z],default=-1),'| highway',hw,'| single joint seen',i,'laps, then',odd[i:i+9],flush=True)
