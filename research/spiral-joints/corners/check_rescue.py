# independent simulation of the "corner changed" survivor
D=[(0,1),(1,0),(0,-1),(-1,0)]; V="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
L=open('T_2888.txt').read().split('\n'); r,c,h=map(int,L[0].split()); g=set()
for i,l in enumerate(L[1:]):
    for j,ch in enumerate(l):
        if ch=='X': g.add((j,-i))
x,y=c,-r
def go(n,rec=None):
    global x,y,h
    for _ in range(n):
        p=(x,y)
        if p in g: g.discard(p); h=(h+3)%4; b='L'
        else: g.add(p); h=(h+1)%4; b='R'
        if rec is not None: rec.append(b)
        x+=D[h][0]; y+=D[h][1]
go(200000); g^={(255,-237),(257,-237),(258,-234)}; go(285826); g^={(297,-240),(297,-236),(298,-236)}
w=[]; go(4000000,w); w=''.join(w); R=[];i=0
while 1:
    i=w.find(V*3,i)
    if i<0: break
    j=i
    while w[j:j+32]==V: j+=32
    R.append((i,(j-i)//32)); i=j
T=[(n,w[s+32*n:t]) for (s,n),(t,_) in zip(R,R[1:])]
print([(a,len(b)) for a,b in T[:14]]); print([(a,len(b)) for a,b in T[-17:]])
ref=T[-9:-1]; bad=[k for k,(a,b) in enumerate(T) if b!=ref[(k-(len(T)-9))%8][1]]; print('tokens',len(T),'last irregular token index',max(bad),'highway tail',w[-3000:-104]==w[-2896:])
for n in sorted({b for a,b in T[-17:]},key=len)[:2]: print(len(n),n)
