"""Separate check: build the start as a set of black squares, then run a plain ant. Builds the wall by its own code.
usage: verify.py "m0:20 j0:4 s0:5" LAPS WORDDIR [OUTFILE]"""
import sys,os
D=[(0,1),(1,0),(0,-1),(-1,0)]
V="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
J=["RRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRLRRRRLLLLRLR","RRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLR"]
objs=[(o[0],int(o[1]),int(o.split(':')[1])) for o in sys.argv[1].split()]; N=int(sys.argv[2])
W={'j':J,'m':open(sys.argv[3]+'/mover_words.txt').read().split(),'s':open(sys.argv[3]+'/step_words3.txt').read().split()}
def track(w,x,y):
    h=0;P=[]
    for c in w: P.append((x,y)); h=(h+(3 if c=='L' else 1))%4; x+=D[h][0]; y+=D[h][1]
    assert h==0; return P,x,y
OFF={'j':(0,2),'m':(0,4),'s':(0,0)}; SP={'j':0,'m':-2,'s':2}
# start column of every object on lap 0, first V at column 0
x=0; col=[]; 
for k,p,g in objs: x-=4*g; col.append(x-OFF[k][p]); x=track(W[k][p],x,0)[1]
L=int(os.environ.get("LEN","800")); START=L; END=x-L-100
def word(n):
    x=START-6*n; w=''
    for (k,p,g),c in zip(objs,col):
        t=(p+n)%2; a=c+SP[k]*n+OFF[k][t]; assert (x-a)%4==0 and x>=a; w+=V*((x-a)//4)+W[k][t]; x=track(W[k][t],a,0)[1]
    while x>END+8*n: w+=V; x-=4
    return w
# a square is black at the start iff the planned laps first meet it with a left turn
black={}; cur={}
for n in range(3):
    w=word(n)
    for q,c in zip(track(w,START-6*n,2*n)[0],w):
        b=c=='L'; assert cur.get(q,b)==b,('contradiction',n,q); black.setdefault(q,b); cur[q]=not b
B={q for q,b in black.items() if b}
if len(sys.argv)>4:
    with open(sys.argv[4],'w') as f:
        f.write(f"# {sys.argv[1]}  lap n starts at ({START}-6n, 2n) heading +y; black square: turn left\n"); f.writelines(f"{a} {b}\n" for a,b in sorted(B))
def split(w):
    out=[];last=0;i=0
    while True:
        i=w.find(V*3,i)
        if i<0: break
        j=i
        while w.startswith(V,j): j+=32
        if i>last: out.append((len(w[last:i]),last))
        last=i=j
    return out
print('black squares at the start',len(B),'end column',END)
for n in range(N):
    x,y,h=START-6*n,2*n,0; w=[]; xs=[]
    while x>END+60+8*n:
        if len(w)<96:               # restart rule of the local model: the first three V of a lap are forced
            (B.add if V[len(w)%32]=='L' else B.discard)((x,y))
        b=(x,y) in B
        if b: B.discard((x,y)); h=(h+3)%4
        else: B.add((x,y)); h=(h+1)%4
        w.append('L' if b else 'R'); xs.append((x,y)); x+=D[h][0]; y+=D[h][1]
        if len(w)>300000 or len(w)>6000 and len(w)%1000==0 and w[-3120:-104]==w[-3016:]: print('lap',n,'LOST after',len(w),'turns, at',(x,y)); sys.exit()
    s=''.join(w); assert s.startswith(V*3),n
    print('lap',n,'|',' '.join(f"{L}@{xs[i][0]},{xs[i][1]-2*n}" for L,i in split(s)))
print('ALIVE',N)
