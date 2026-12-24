exec(open('go.py').read().split('import collections')[0])
import json
def cl(cs,ns):
    r=solve(cs,None,ns); return r and r[0]==0==r[1]
out={}
for lab,conc,k in (('27',C27,[3,4,3,3,0,3]),('57',Q+C27,None),('49',C49,[3,3,3,3,0,3])):
    ksl=[k] if k else [list(t[:4])+[0,t[4]] for t in itertools.product((3,4),repeat=5)]
    best=None
    for k in ksl:
        cs=[X(k[i]) if s=='x' else conc for i,s in enumerate('xxxxcx')]
        r=solve(cs,None,[10]*6)
        if r is None: continue
        o,adv=r[2],r[3]
        R=range(1,26)
        for n0 in R:
          for n3 in range(1,14):
            for a in range(2,9):
              for b in range(2,9):
                ns=[n0,10,10,n3,a,b]
                dx,dy,*_=solve(cs,None,ns)
                # walls 1,2 fixed by closure
                ax=0 if adv[o[1]][0] else 1; d1=(dx,dy)[ax]*(1 if adv[o[1]][ax]>0 else -1); d2=(dx,dy)[1-ax]*(1 if adv[o[2]][1-ax]>0 else -1)
                ns[1]+=d1; ns[2]+=d2
                if min(ns)<1 or max(ns)>30 : continue
                if best and sum(ns)>=best[1]+3: continue
                assert cl(cs,ns)
                f,e=check(cs,ns,2)
                if f is None: continue
                f,e=check(cs,ns,14)
                if f is None or any(e[-4:]): continue
                q=sum(c=='L' for c in f.values())
                if best is None or q<best[0]: best=(q,sum(ns),k,ns,e)
    print(lab,best,flush=True); out[lab]=best
json.dump(out,open('small.json','w'))
