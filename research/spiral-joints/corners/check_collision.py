V="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
L=open('T_2888.txt').read().split('\n'); r0,c0,h0=map(int,L[0].split())
def run(flips,N):
    B={(j,-i) for i,l in enumerate(L[1:]) for j,ch in enumerate(l) if ch=='X'}
    x,y,h=c0,-r0,h0; o=bytearray(); hw=None
    for t in range(N):
        if t==200000:
            for c in flips: B^={c}
        p=(x,y)
        if p in B: B.remove(p); h=(h-1)%4; o.append(76)
        else: B.add(p); h=(h+1)%4; o.append(82)
        if h==0:y+=1
        elif h==1:x+=1
        elif h==2:y-=1
        else:x-=1
        if t%10000==9999 and t>210000 and o[-5200:-104]==o[-5096:]: return o.decode(),t+1
    return o.decode(),None
def toks(w,start):
    R=[];i=w.find(V*3,start)
    while i>=0:
        j=i
        while w[j:j+32]==V:j+=32
        R.append((i,(j-i)//32)); i=w.find(V*3,j)
    return [(s,n,len(w[s+32*n:s2])) for (s,n),(s2,_) in zip(R,R[1:])]
F=[(255,-257),(257,-257),(258,-254)]
w,e=run(F,2000000); base={49,303,363}; T=toks(w,200000)
print('flipped: highway detected at',e)
for a,b in zip(T,T[1:]):
    if a[2] not in base: print(a[0],'V before',a[1],'word',a[2],'then V',b[1],'corner',b[2])
w,e2=run([],e); T=toks(w,200000); print('control highway',e2,'non-base words',[t for t in T if t[2] not in base],'laps',len(T)/8,'steps',len(w))
