# python3 attack.py DIR SEED N: random option combinations of ../period-138/strip.cpp on small cases with known answers.
import sys,random,subprocess
from math import gcd
from brute import words
d=sys.argv[1]; R=random.Random(int(sys.argv[2])); N=int(sys.argv[3]); D=((1,0),(0,1),(-1,0),(0,-1))
canon=lambda w:min(w[i:]+w[:i] for i in range(len(w)))
def rows(w,v): # number of levels across v, for the rotation that has drift v
    for h0 in range(4):
        x=y=0;h=h0;p=[]
        for c in w: p.append((x,y));h=(h+(3 if c=='R' else 1))&3;x+=D[h][0];y+=D[h][1]
        if (x,y)==v: T=[(px*y-py*x)//gcd(x,y) for px,py in p];return max(T)-min(T)+1
    raise SystemExit('drift')
cases=[]
for P in range(8,23,2):
    for (a,b),W in words(P,d).items():
        if b>0 and a+b<=7:
            for v in {(a,-b),(b,a)}: cases.append((P,v,{w:rows(w,v) for w in W}))
        elif b==0: pass
bad=0; big=0; ab=0
for t in range(N):
    P,v,W=R.choice(cases); o=[R.randint(1,P-2)]
    L=R.choice([0,0]+list(range(1,max(W.values())+2)))
    if L: o+=['--rows',L]
    for c in sorted(R.sample(range(1,P),R.randint(0,3))): o+=['--stage',c]
    if R.random()<.6: o+=['--bound',R.randint(2,P)]
    lst=R.random()<.6
    if lst: o+=['--list']
    out=subprocess.run([d+'/'+R.choice(['strip','strip16']),*map(str,(*v,P,*o)),'--free'],capture_output=True,text=True).stdout
    need={w for w in W if W[w]>=L}
    if 'rows too large' in out: ab+=1;continue  # honest abort, exit code 3
    if 'COMPLETE' not in out: bad+=1;print('NOT COMPLETE',v,P,o,out[-80:]);continue
    if lst:
        E={canon(l.split()[1].translate({48:82,49:76})) for l in out.split('\n') if l.startswith('CYC')}
        ok=need<=E<=set(W)
    else: ok=not need or 'WORD' in out
    big+=bool(need)
    if not ok: bad+=1;print('LOST',v,P,o,len(need))
print('cases',len(cases),'runs',N,'with words to find',big,'honest aborts',ab,'FAILURES',bad)
