from build import *
def tryout(shape,conc,ks,base_ns,lab):
    cs=[X(ks[i]) if s=='x' else conc for i,s in enumerate(shape)]
    r=solve(cs,None,base_ns)
    if not r: return None
    dx,dy,o,adv=r; g=grow(cs); ns=list(base_ns)
    # spend the correction on growing walls (always lengthening)
    for ax,d in((0,dx),(1,dy)):
        for q in range(4):
            a=adv[q][ax]//4
            if a and a*d>0:
                k=next(i for i in range(len(cs)) if o[i]==q and g[i]); ns[k]+=abs(d); break
    f,e=check(cs,ns,14)
    return cs,ns,f,e
import collections
for conc,lab in((C49,'49'),(C27,'27')):
    st=collections.Counter(); best=None
    for ks in itertools.product(range(4),repeat=5):
        k=list(ks[:4])+[0]+[ks[4]]   # wall list: growing.. notch corner at index 4
        shape='xxxxcx'
        for wl in ((12,12,12,12,6,6),(20,20,20,20,8,8)):
            r=tryout(shape,conc,k,wl,lab)
            if r is None: st['no closure']+=1;break
            cs,ns,f,e=r
            if f is None: st['clash']+=1; continue
            st['ok, white after lap %s'%(max([i for i,z in enumerate(e) if z],default=-1))]+=1
            if e[-1]==0:
                n=sum(c=='L' for c in f.values())
                if best is None or n<best[0]: best=(n,k,ns,e)
            break
    print(lab,dict(st),best)
