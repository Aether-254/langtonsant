import sys,re
F=eval('['+re.search(r'SPIRAL flips=\[(.*?)\] ',open('results/mutate_L49.txt').read()).group(1)+']'); print('flips',F)
V="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"; D=[(0,1),(1,0),(0,-1),(-1,0)]
L=open('L_594.txt').read().split('\n'); x0,y0,h=map(int,L[0].split()); g={}
for i,l in enumerate(L[1:]):
    for j,ch in enumerate(l):
        if ch=='X': g[j,-i]=1
x,y=y0,-x0; w=[];P=[]
for t in range(200000+4000000):
    if t==200000:
        for c in F: g[c]=g.get(c,0)^1
    v=g.get((x,y),0); w.append('L' if v else 'R'); P.append((x,y)); g[x,y]=v^1; h=(h+(3 if v else 1))%4; x+=D[h][0]; y+=D[h][1]
w=''.join(w); R=[];i=200000
while 1:
    i=w.find(V*3,i)
    if i<0:break
    j=i
    while w[j:j+32]==V:j+=32
    R.append((i,(j-i)//32));i=j
T=[(n,w[s+32*n:s2],P[s],P[s+32*n],P[s2],s) for (s,n),(s2,_) in zip(R,R[1:])]
J=[t for t in T if len(t[1]) in(476,556)]
print('final step',len(w),'joints',len(J),'extent',max(abs(a)+abs(b) for a,b in P[-9999:]))
for t in J[:4]+J[-6:]: print(len(t[1]),'step',t[5],'V before',t[0],'wall start',t[2],'joint start',t[3],'joint end',t[4])
print({len(t[1]):t[1] for t in J})
