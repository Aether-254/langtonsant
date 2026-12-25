"""Controls for strip.cpp.  usage: python3 check.py BUILD_DIR   (about 10 minutes)
1. Against brute.c: all words of period 8..20 on any periodic background, for every drift with
   |a|+|b|<=7, for every window of row numbers, with and without --stage.
2. Against planted.c: longer words (P=30..68, drifts (2,2),(3,3),(3,1),(3,-1),(2,0)) found by running
   the ant on random backgrounds; strip must list every one with the largest row numbers.
3. --bound together with --rows must lose no word.
4. The repository's period-44 word with drift (0,4) (DualFrontCountermodel.lean) must be listed.
5. White background: the 104-step highway must be found, and only it."""
import subprocess,sys
from math import gcd
from collections import defaultdict
B=sys.argv[1]
D=((1,0),(0,1),(-1,0),(0,-1))
canon=lambda w:min(w[i:]+w[:i] for i in range(len(w)))
def run(*a): return subprocess.run([str(x) for x in a],capture_output=True,text=True).stdout
def rows(w,want=None):
    for h0 in range(4):
        x=y=0;h=h0;p=[]
        for c in w:
            p.append((x,y));h=(h+(1 if c=='1' else 3))&3;x+=D[h][0];y+=D[h][1]
        if want in (None,(x,y)):
            T=[(px*y-py*x)//gcd(x,y) for px,py in p];return max(T)-min(T)+1
def strip(a,b,P,*o):
    out=run(B+"/strip",a,b,P,"--list",*o)
    assert out.rstrip().endswith("COMPLETE"),out[-200:]
    return {canon(l.split()[1]) for l in out.split('\n') if l.startswith("CYC")}
bad=0
for P in range(8,21,2):
    W=defaultdict(set)
    for l in run(B+"/brute",P,1).split('\n'):
        if l.startswith("W"):
            _,a,b,w=l.split();a=int(a);b=int(b)
            if a+abs(b)<=7: W[a,b].add(canon(w))
    n=0
    for (a,b),S in sorted(W.items()):
        r={w:rows(w,(a,b)) for w in S};n+=1
        if strip(a,b,P,"--free")!=S: bad+=1;print("DIFF",P,a,b)
        for L in range(1,max(r.values())+2):
            for o in (["--rows",L,"--maxrows",L],["--rows",L]):
                E=strip(a,b,P,"--free",*o,"--stage",3,"--stage",6)
                need={w for w in S if (r[w]==L if len(o)==4 else r[w]>=L)}
                if not need<=E<=S: bad+=1;print("DIFF",P,a,b,o)
    print("P",P,"drifts",n,"words",sum(map(len,W.values())),"differences so far",bad,flush=True)
for a,b,PM in ((2,-2,68),(3,-3,50),(3,1,50),(3,-1,50),(2,0,56)):
    pl={}
    for l in run(B+"/planted",a,b,60000,110,1).split('\n'):
        if l: w=canon(l.split()[0]);pl[w]=rows(w)
    runs=need_total=0
    for P in sorted({len(w) for w in pl if 30<=len(w)<=PM}):
        L=max(r for w,r in pl.items() if len(w)==P)-1   # the two largest row numbers seen
        need={w for w,r in pl.items() if len(w)==P and r>=L}
        E=strip(a,b,P,"--free","--rows",L,"--stage",P//5,"--stage",P*3//10,"--stage",P*2//5)
        runs+=1;need_total+=len(need);bad+=len(need-E)
        if need-E: print("MISSING",a,b,P,L,len(need-E))
    print("planted, drift",(a,b),"periods 30..",PM,"runs",runs,"words",need_total,"failures so far",bad,flush=True)
for P in (26,30):                                # --rows together with --bound
    al=strip(3,-3,P,"--free");r={w:rows(w,(3,-3)) for w in al}
    for L in range(3,13):
        E=strip(3,-3,P,"--free","--rows",L,"--stage",8,"--stage",12,"--bound",P//2);need={w for w in al if r[w]>=L}
        if not need<=E<=al: bad+=1;print("DIFF bound",P,L)
    print("P",P,"with --bound: words",len(al),"failures so far",bad,flush=True)
S={0,5,8,13,15,16,18,19,22,23,25,27,32,35,40,42}
E=strip(4,0,44,"--free");k=canon(''.join('1' if i in S else '0' for i in range(44)))
bad+=k not in E;print("period-44 word listed:",k in E,"of",len(E))
std="00110000110100001011110000100100001111010000100001111010000101100111100110000110010110110101100001101100"
for o in ([],["--rows",11,"--maxrows",11],["--rows",11,"--stage",25,"--stage",35,"--stage",45]):
    E=strip(2,-2,104,*o);bad+=E!={canon(std)};print("104, options",o,"found exactly the highway:",E=={canon(std)})
E=strip(2,-2,104,"--rows",12,"--stage",25,"--stage",35,"--stage",45);bad+=len(E);print("104 with 12 or more rows: words",len(E))
print("FAILURES",bad)
