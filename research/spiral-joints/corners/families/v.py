import glob,re
from m import *
def norm(ph,f,o):
    w=V*16+V[:ph]+o+V[f:]+V*16
    i=0
    while w[i:i+32]==V: i+=32
    j=len(w)
    while w[j-32:j]==V and j-32>=i: j-=32
    return w[i:j]
A={}
for fn in sorted(glob.glob('r_*.txt')):
    for l in open(fn):
        if l.startswith('WORD'):
            _,t,p,f,o=l.split(); A.setdefault(norm(int(p),int(f),o),(t,set()))[1].add(fn)
W49="RRRLRLLLLRRRRLRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
ws=sorted(A,key=len); prev=''
def canon(w): # compare as bi-infinite words
    return (V*8+w+V*8)
for w in ws[:12]: print(len(w),A[w][0],sorted(A[w][1]),'(bad,B,H,disp)',check(w),'KNOWN49' if w==W49 or canon(W49).find(w)>=0 and len(w)<=49+64 else '',w)
Q="LRRLRRRRLLLLRLRRRRLRRRRLLLLRLR"; C="LLLLRRRRLRLLLLRLRRRRLLLLRLR"; fam=lambda pre,j: V[:pre]+Q*j+C
F={norm(0,0,fam(p,j)):(p,j) for p in(0,22) for j in range(40)}
print('Q',len(Q),walk(Q)[1],'C',len(C)); print('enumerated',len(A),'outside family:',[w for w in A if w not in F],'members',sorted(F[w] for w in A if w in F))
def sim(W,laps=6,k=30,off=8,s=(2,2)):
    w=V*k+W+V*k; P,_=walk(w); n=defaultdict(int)
    for p in P:n[p]+=1
    g={}
    lo=min(min(p) for p in P)-20
    for (x,y) in set(P):  # only squares met by lap 0; deeper laps never look below
        q=(x+s[0],y+s[1]);par=0
        for _ in range(300): par^=n.get(q,0)&1;q=(q[0]+s[0],q[1]+s[1])
        g[x,y]=par
    for l in range(laps):
        st=32*(4+3*l) # start inside, away from the cut end; the first period only settles the new edge
        x,y=P[st];x+=2*l;y+=2*l;h=0
        for t in range(st,len(w)-32*(4*l+4)):
            v=g.get((x,y),0)
            if 'RL'[v]!=w[t]:
                if t<st+32: v='RL'.index(w[t])   # start edge: no earlier wall there
                else: return False,l,t
            g[x,y]=v^1;h=(h+(3 if v else 1))%4;x+=D[h][0];y+=D[h][1]
    return True
print('equation, j<40:',all(check(w)[0]==0 for w in F)); print('direct simulation, 6 laps, j=0..12:',{(p,j):sim(fam(p,j)) for p in(0,22) for j in range(13)})
print('negative control (wrong word):',check(C[:-3])[0],sim('RRLL'+C))
