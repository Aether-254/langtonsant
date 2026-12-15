#!/usr/bin/env python3
"""Generate untrusted candidate masks; closure is checked by the Lean kernel."""
from pathlib import Path
from collections import Counter, defaultdict
import sys

ENTRY = 7
GROUP = 4
D, B, P = 16, 64, 146

def poses(a):
    while a:
        t = (a & -a).bit_length()-1
        yield t%D, t//D-B
        a &= a-1

def place(a,d):
    return a<<(D*d) if d>=0 else a>>(-D*d)

def normalize(a):
    shift = ((a.bit_length()-1)//D-B)//2*2
    g = place(a,-shift)
    assert place(g,shift) == a
    assert all(0<=x<16 and -18<=y<2 for x,y in poses(g))
    return g

def search(pool,k):
    contacts = defaultdict(list)
    for cost,gs in pool.items():
        for g,(q,v,w) in gs.items():
            for x,y in poses(g):
                contacts[cost,x,y%2].append((g,y,q,v,w))
    cards = {}
    jobs = [(0,0,0,0,1,1,0,0,0,0)]
    while jobs:
        b,u,x,y,d,c,t,q,v,w = jobs.pop()
        while 0<=x and t<P:
            if q>16 or 2*c+v>38 or 3*c+q>49 or c+q+v>38 or w>11:
                break
            assert x<13 and -24<=y<=24
            j = D*(B+y)+x
            cell = 1<<j
            if c<k and not (b|u)&cell:
                for z in range(1,k-c+1):
                    for g,gy,q2,v2,w2 in contacts[z,x,y%2]:
                        a = place(g,y-gy)
                        if not a&(b|u):
                            jobs.append((a|b,u,x,y,d,c+z,t,q+q2,v+v2,w+w2))
            u |= cell
            d = (d+(-1 if b&cell else 1))%4
            b ^= cell
            x += (d==1)-(d==3)
            y += (d==0)-(d==2)
            q += (d==1 and x==1)
            v += (d==1 and x==2)
            w += (d==1 and x==3)
            t += 1
        if x<0 and c==k and t<P:
            if q>15 or 2*c+v>35 or 3*c+q>45 or c+q+v>35 or w>10:
                continue
            code = normalize(b)
            r,s,u = cards.get(code,(99,99,99))
            cards[code] = min(r,q),min(s,v),min(u,w)
    return cards



def frontier(pool):
    """Record early sites. Later branch sizes serve only to balance proof costs."""
    sizes=[0]+[len(pool[k]) for k in range(1,12)]
    assert sizes==[0,1,1,2,6,21,81,280,947,2991,8572,16301]
    # stats = partial,solid,partialTrials,cardRows,contacts,returns,
    stat=defaultdict(lambda:[0]*6)
    contacts=defaultdict(list)
    for z,gs in pool.items():
        for g,(q,v,w) in gs.items():
            for x,y in poses(g):
                contacts[z,x,y%2].append((g,y,q,v,w))
    pres=[]
    jobs=[(0,0,0,0,1,1,0,0,0,0,0,-1)]
    while jobs:
        b,u,x,y,d,c,t,q,v,w,h,i=jobs.pop()
        stats=stat[i]
        stats[4]+=1
        while t<P:
            if q>16 or 2*c+v>38 or 3*c+q>49 or c+q+v>38 or w>11: break
            if x<0:
                if c==12 or q>15 or 2*c+v>35 or 3*c+q>45 or c+q+v>35 or w>10:break
                stats[5]+=1
                break
            j=D*(B+y)+x
            cell=1<<j
            if c<12 and not (b|u)&cell:
                stats[2]+=1
                if c<ENTRY:
                    sid=len(pres)
                    pres.append((c,b,x,y,j,u,d,t,q,v,w,h))
                for z in range(1,13-c):
                    if not c<ENTRY<=c+z:
                        if z<=3:
                            stats[3]+=sizes[z] if x<z else 0
                        else:
                            stats[3]+=10*sizes[z]
                    for g,gy,q2,v2,w2 in contacts[z,x,y%2]:
                        a=place(g,y-gy)
                        if not a&(b|u):
                            ii=(c,z,sid,g>>(16*46)) if c<ENTRY<=c+z else i
                            jobs.append((a|b,u,x,y,d,c+z,t,q+q2,v+v2,w+w2,h|a,ii))
            u|=cell
            d=(d+(-1 if b&cell else 1))%4
            b^=cell
            x+=(d==1)-(d==3)
            y+=(d==0)-(d==2)
            q+=(d==1 and x==1)
            v+=(d==1 and x==2)
            w+=(d==1 and x==3)
            t+=1
            stats[c==12]+=1
    assert len(pres)==1179
    return pres,stat

def wt(a):
    return round(a[0]*2.5+a[1]+a[2]+a[3]*0.14+a[4]+a[5]*3)
Ns=[0,3,5,7,17,23,81]
Ms=[0,1,1,1,7,31,105,223,275,499,941,613]
def site(i):
    c,b,x,y,j,*_=pres[i]
    return (b+3*j)%Ns[c]
def shape(limit):
    ss=Counter((p[0],site(i)) for i,p in enumerate(pres))
    byjob=defaultdict(Counter)
    for t,a in st.items():
        if t==-1:continue
        c,k,i,g=t
        byjob[c,k][site(i),g%Ms[k]]+=wt(a)
    batches=[]
    for c in range(1,7):
        for k in range(7-c,13-c):
            sz=Counter((g>>(16*46))%Ms[k] for g in pool[k])
            wlen=0
            lo=0
            for l in range(Ns[c]*Ms[k]):
                i,j=divmod(l,Ms[k])
                w=byjob[c,k][i,j]+7+round(ss[c,i]*(2+sz[j]*(2 if k>3 else .5)))
                if l>lo and (wlen+w>limit or l-lo>=200):
                    batches.append((c,k,lo,l-lo,wlen))
                    lo=l;wlen=0
                wlen+=w
            batches.append((c,k,lo,Ns[c]*Ms[k]-lo,wlen))
    return batches

def header(name,imports):
    f=Path(name+".lean").open("w",encoding="utf-8")
    for module in imports:
        print("import "+module,file=f)
    print("\nnamespace LangtonsAnt.FreshPieces.Halo\n",file=f)
    return f
def finish(f):
    print("end LangtonsAnt.FreshPieces.Halo",file=f)
    f.close()

def tree(bins, i, j, pad):
    if j==i+1:
        return "["+(",\n"+pad+" ").join(bins[i])+"]"
    k=(i+j)//2
    a=tree(bins,i,k,pad+"  ")
    b=tree(bins,k,j,pad+"  ")
    if a==b:return a
    return f"if r < {k} then\n{pad}  {a}\n{pad}else\n{pad}  {b}"

def choice(f,name,labels):
    print(f"def {name} : Nat → Nat → List "+("Site" if name=="gate" else "Nat"),file=f)
    for k,fn in labels:
        print(f"  | {k} => {fn}",file=f)
    print("  | _ => fun _ => []\n",file=f)

def put_sites():
    out=header("HaloSites",["HaloKey"])
    for c in range(1,7):
        bins=[[] for _ in range(Ns[c])]
        for i,(cc,b,x,y,j,u,d,t,q,v,w,h) in enumerate(pres):
            if c==cc:
                z=3811380399+807403776*c+270532609*q+2097280*v+16384*w
                bins[site(i)].append(f"⟨{145-t},{c},{b:#x},{u:#x},{h:#x},{z},{j+1},{d}⟩")
        print(f"def entries{c} (r : Nat) : List Site :=\n  "+tree(bins,0,Ns[c],"  ")+"\n",file=out)
    choice(out,"gate",[(c,"entries"+str(c)) for c in range(1,7)])
    finish(out)

def encode(pool):
    return sorted((g>>(16*46))*32768+1024*w+32*v+q for g,(q,v,w) in pool.items())


def bins_for(k):
    bins=[[] for _ in range(Ms[k])]
    for g in encode(pool[k]):
        bins[(g//32768)%Ms[k]].append(hex(g))
    return bins

def put_cards():
    out=header("HaloBase",[])
    print("def plain : Nat → List Nat",file=out)
    for k in range(1,6):
        print(f"  | {k} => ["+",\n          ".join(map(hex,encode(pool[k])))+"]",file=out)
    print("  | _ => []\n",file=out)
    for k in range(1,9):
        bins=bins_for(k)
        name="r" if Ms[k]>1 else "_r"
        print(f"def table{k} ({name} : Nat) : List Nat :=\n  "+tree(bins,0,Ms[k],"  ")+"\n",file=out)
    finish(out)
    imports=["HaloSites","HaloBase"]
    body=[]
    for k,parts in [(9,1),(10,3),(11,5)]:
        bins=bins_for(k)
        body.append(f"def table{k} (r : Nat) : List Nat :=")
        for p in range(parts):
            mod=f"HaloCards{k}p{p}"
            imports.append(mod)
            a=p*Ms[k]//parts
            b=(p+1)*Ms[k]//parts
            out=header(mod,[])
            fn=f"cards{k}p{p}"
            print(f"def {fn} (r : Nat) : List Nat :=\n  "+tree(bins,a,b,"  ")+"\n",file=out)
            finish(out)
            body.append(f"  if r < {b} then {fn} r else" if p+1<parts else f"  {fn} r\n")
    out=header("HaloPool",imports)
    print("\n".join(body),file=out)
    choice(out,"bin",[(k,"table"+str(k)) for k in range(1,12)])
    finish(out)

def merge(a,b):
    if a+1==b:return f"(unit part_{a})"
    m=(a+b)//2
    return f"(join {merge(a,m)} {merge(m,b)})"

def put_checks(batches):
    output=header("HaloPrefix",["HaloMachine"])
    limits="set_option maxRecDepth 20000\nset_option maxHeartbeats 30000000\n"
    print(limits,file=output)
    print("theorem initial : walk 146 1 0 0 0 (pack 1 0 0 0) 1025 1 = true := by decide +kernel\n",file=output)
    finish(output)
    groups=(len(batches)+GROUP-1)//GROUP
    intervals=defaultdict(list)
    imports=["HaloPrefix"]
    for g in range(groups):
        mod=f"HaloChecks{g}"
        imports.append(mod)
        output=header(mod,["HaloMachine"])
        print(limits,file=output)
        # Some later bins are sparse but individual contacts are expensive.
        # Split those segments internally; the public part statements and
        # the assembled 36-grid certificate are unchanged.
        limit = 24 if g>=209 and g!=297 else 200
        helper=False
        for i in range(g*GROUP,min(len(batches),g*GROUP+GROUP)):
            c,k,a,n,_=batches[i]
            claim=f"theorem part_{i} : segment {c} {k} {a} {n} = true"
            if n<=limit:
                print(f"{claim} := by decide +kernel\n",file=output)
            else:
                if not helper:
                    print('''private theorem adjacent {c k a b n m : Nat}
    (h : segment c k a n = true) (h' : segment c k b m = true)
    (he : a+n=b := by rfl) : segment c k a (n+m) = true := by
  have ha := join (unit h) (unit h') he
  apply List.all_eq_true.mpr
  intro i hi
  have := List.mem_range.mp hi
  exact ha (a+i) (by omega) (by omega)
''',file=output)
                    helper=True
                leaves=[]
                for off in range(0,n,limit):
                    leaf=f"small_{i}_{off}"
                    print(f"private theorem {leaf} : segment {c} {k} {a+off} {min(limit,n-off)} = true := by decide +kernel\n",file=output)
                    leaves.append(leaf)
                term=leaves.pop()
                for item in reversed(leaves):
                    term=f"(adjacent {item} {term})"
                print(f"{claim} := by\n  have checkedPart := {term}\n  exact checkedPart\n",file=output)
            intervals[c,k].append(i)
        finish(output)
    out=header("HaloCertificate",imports)
    print("set_option maxRecDepth 20000\nset_option maxHeartbeats 6000000\nset_option exponentiation.threshold 4096\n",file=out)
    for (c,k),ixs in intervals.items():
        print(f"private theorem batch_{c}_{k} : Block {c} {k} 0 (siteCount {c} * cardCount {k}) := by",file=out)
        print("  have assembled := "+merge(ixs[0],ixs[-1]+1)+"\n  exact assembled\n",file=out)
    print("theorem checked : Certificate := by",file=out)
    print("  refine ⟨?_,initial⟩",file=out)
    print("  intro c k hc hc' hl hu",file=out)
    print("  rcases (show c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 by omega) with rfl|rfl|rfl|rfl|rfl|rfl",file=out)
    for c in range(1,7):
        ks=range(7-c,13-c)
        print("  · rcases (show "+" ∨ ".join(f"k={k}" for k in ks)+" by omega) with rfl|rfl|rfl|rfl|rfl|rfl",file=out)
        for k in ks:print(f"    · exact batch_{c}_{k}",file=out)
    print("\n#print axioms checked\n",file=out)
    finish(out)

if __name__=="__main__":
    if len(sys.argv)!=1:raise SystemExit("Run in a fresh build directory with no arguments.")
    pool={}
    for k in range(1,12):
        pool[k]=search(pool,k)
    pres,st=frontier(pool)
    batches=shape(9000)
    assert len(batches)==1215
    put_sites()
    put_cards()
    put_checks(batches)
