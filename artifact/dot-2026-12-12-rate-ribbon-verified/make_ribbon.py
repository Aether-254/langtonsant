#!/usr/bin/env python3
"""Untrusted planner for the finite eight-arc certificate; standard library only."""
from collections import defaultdict
from pathlib import Path
import sys

# At a given depth all entries share a view of this shape.
SHAPES = [(2,0),(2,2),(4,2),(4,2),(4,2),(4,2),(4,4),(6,4),(6,0)]
WORDS = ('RRRLLRRRRLLRLRRRRL', 'RRLLRRRRLLRRLRRRRL', 'RRRLLLLRLRRRRL')
DU = (-1,0,1,0)
DV = (0,1,0,-1)
WANTED = 0x180000000f0000003a0000002c0000000000000000
MASK = 0x180000007f0000007f0000007f0000000000000000
CAP = 16512
LIMIT = 5700

def classes(data, W, H):
    lanes = defaultdict(list)
    for D, X, Y in data:
        lanes[D].append((X,Y))
    stride = 32*max(W,H)
    size = max(1, CAP//stride)
    for D, keys in sorted(lanes.items()):
        # Closely related views are batched to share subtrees.
        keys.sort(key=lambda xy:(xy[1],xy[0]))
        for j in range(0,len(keys),size):
            pairs = keys[j:j+size]
            cols = sum(X<<(stride*i) for i,(X,Y) in enumerate(pairs))
            rows = sum(Y<<(stride*i) for i,(X,Y) in enumerate(pairs))
            bits = sum(1<<(stride*i) for i in range(len(pairs)))
            yield D,cols,rows,bits

def trial(stage,pos,W,H,Wp,Hp,group,outputs,detail):
    """Return shard weights. During execution the kernel checks every edge."""
    D,cols,rows,active = group
    A = stage%2==0
    qx = H+int(A)
    qy = W+int(not A)
    cw = 1 if pos else 3
    ccw = 4-cw
    maskX = (1<<(32*Wp))-1
    maskY = sum(0xfffffffc<<(32*n) for n in range(Hp))
    ncalls = nhits = nraw = 0
    jobs = []
    def accept(e,x,y,m):
        nonlocal nhits,nraw
        nraw += 1
        if e>16+int(not A) or e%2==A: return 0
        def black(i,v):
            u = e-i if pos else e+i
            if u<0 or (u>=W and v>=H): return None
            j = u*32+v
            val = (cols>>j if u<W else rows>>(v*32+u)) & m
            return m^val if x>>j&1 else val
        def yes(i,v):
            z = black(i,v)
            return z if z is not None else m
        def no(i,v):
            z = black(i,v)
            return m^z if z is not None else m
        if A:
            good = no(1,0)&yes(0,0)&yes(0,1)&yes(1,1)
        else:
            good = (no(1,0)&yes(0,0)&yes(0,1)&no(1,1)&no(1,2)&no(0,2)) | (yes(1,0)&yes(2,0)&no(3,0)&no(0,0))
        count = good.bit_count()
        nhits += count
        while good:
            bit=good&-good
            j=bit.bit_length()-1
            nx=(((rows>>j)^y)<<64)&maskX
            ny=(((cols>>j)^x)<<2)&maskY
            if stage==7:
                assert not pos and e==5 and nx&MASK==WANTED
            outputs.add((e,nx,ny))
            good^=bit
        return 9*count+(1 if A else 3)

    def splice(f,state,budget,branches):
        ids=[]
        bulk=[]
        for job,cost,key in branches:
            if key is not None:
                ids.append(key)
            else:
                bulk.append((cost,job))
                budget+=cost
        if budget>LIMIT:
            bulk.sort(reverse=True)
            for cost,job in bulk:
                if budget<=LIMIT: break
                ids.append(len(jobs))
                jobs.append((f-1,job,[],cost))
                budget-=cost
        if ids or state is None:
            key=len(jobs)
            jobs.append((f,state,ids,budget))
            return 0,key
        return budget,None

    def visit(f,state):
        nonlocal ncalls
        ncalls+=1
        r,u,v,d,x,y,m=state
        if f==0: raise ValueError(('no fuel',stage,pos,D,state[:4]))
        if r<=2*v: return 1,None
        if u>=W and v>=H:
            a,r2=r//2,(r+1)//2
            dx=u+1-W
            budget=2
            branches=[]
            for q in range(qx,1+min(a-dx,(r2-1+v)//2),2):
                k=min(a-dx,r2-1-abs(v-q))
                job=(2*k+1,W-1,q,0,x,y,m)
                cost,key=visit(f-1,job)
                branches.append((job,cost,key))
            for q in range(qy,1+u+a-H,2):
                if u+H>q+a: continue
                if H==0:
                    budget+=accept(q,x,y,m)
                    continue
                k=min(a-abs(u-q),r2+H-v-1)
                job=(2*k,q,H-1,3,x,y,m)
                cost,key=visit(f-1,job)
                branches.append((job,cost,key))
            return splice(f,state,budget,branches)
        j=32*u+v
        p=32*v+u
        dark=(cols>>j if u<W else rows>>p)&m
        if x>>j&1: dark^=m
        X=x^(1<<j)
        Y=y^(1<<p)
        budget=1
        branches=[]
        for m2,d2 in ((m^dark,(d+cw)%4),(dark,(d+ccw)%4)):
            if not m2: continue
            s=u+DU[d2];t=v+DV[d2]
            if s<0: continue
            if t<0:
                budget+=accept(u,X,Y,m2)
                continue
            job=(r-1,s,t,d2,X,Y,m2)
            cost,key=visit(f-1,job)
            branches.append((job,cost,key))
        return splice(f,state,budget,branches)

    f=30 if A else 44
    roots=[]
    for word in WORDS[:2] if A else WORDS[2:]:
        u,v,d,x,y,m=1,D,0,0,0,active
        for c in word:
            j=32*u+v
            p=32*v+u
            if u<W or v<H:
                dark=(cols>>j if u<W else rows>>p)&m
                if x>>j&1: dark^=m
                m=dark if c=='L' else m^dark
                if not m: break
            d=(d+(cw if c=='R' else ccw))%4
            x^=1<<j
            y^=1<<p
            u+=DU[d];v+=DV[d]
            if u<0 or v<0: break
        else:
            state=(f-1,u,v,d,x,y,m)
            cost,key=visit(f,state)
            roots.append((state,cost,key))
    splice(f+1,None,60,roots)
    if detail:
        return (ncalls,nhits,nraw),jobs
    return (ncalls,nhits,nraw),[c for _,_,_,c in jobs]

def plan(sign,detail=False):
    data = {(2*g+1,0,0) for g in range(9)}
    result = []
    for stage in range(8 if sign else 5):
        pos = sign ^ bool(stage%2)
        W,H = SHAPES[stage]
        Wp,Hp = (2,0) if not sign and stage==4 else SHAPES[stage+1]
        groups = list(classes(data,W,H))
        outputs=set()
        records=[]
        sums=[0,0,0]
        for group in groups:
            metrics,jobs=trial(stage,pos,W,H,Wp,Hp,group,outputs,detail)
            sums=[a+b for a,b in zip(sums,metrics)]
            records.append(jobs)
        weights = [c[3] if detail else c for jobs in records for c in jobs]
        print(('P' if sign else 'N')+str(stage), len(data),'in', len(groups),'groups',len(outputs),'out',
              *sums,'cost',sum(weights),'proofs',len(weights),'max',max(weights),flush=True)
        result.append((groups,records))
        data=outputs
    if sign:
        assert data and all(e==5 and x&MASK==WANTED for e,x,y in data)
    else:
        assert not data
    return result

# All generated entries are recomputed in Lean. No value from this
# hash construction is itself part of the trusted proof checker.
PRIME = (1<<383)-187
NS = 'LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Plates'
ORDER = []
FILES = {}
MANIFEST = []

def tag(n):
    return str(n) if n<1000000 else hex(n)

def boolean(b):
    return 'true' if b else 'false'

def mapping(groups,W,H):
    raw={}
    for g,(D,X,Y,m) in enumerate(groups):
        while m:
            bit=m&-m
            i=bit.bit_length()-1
            e=(D,(X>>i)&((1<<(32*W))-1),(Y>>i)&((1<<(32*H))-1))
            assert e not in raw and g<65536 and i<65536
            raw[e]=g+65536*i
            m^=bit
    n=len(raw)
    L=max(3,(3*n+3)//4)
    K=max(7,2*n+13)
    for seed in range(1,1000):
        a=pow(0x6cf558ab3d11,3*seed+17+1,PRIME)
        b=pow(0x9dcb31b3d207,3*seed+19,PRIME)
        c=pow(0xaf301438b833,3*seed+20,PRIME)
        base=[[] for _ in range(L)]
        for (e,x,y),code in raw.items():
            h=(a*x+b*y+c*e)%PRIME
            base[h%L].append((h//L%K,code))
        if any(len(set(x for x,_ in t))!=len(t) for t in base):
            continue
        salt=[0]*L
        slot=[-1]*K
        for i in sorted(range(L),key=lambda i:-len(base[i])):
            t=base[i]
            for d in range(min(K,65536)):
                if all(slot[(x+d)%K]<0 for x,_ in t): break
            else:
                raise ValueError('cannot place hash bucket')
            salt[i]=d
            for x,addr in t: slot[(x+d)%K]=addr
        slot=[max(0,x) for x in slot]
        for (e,x,y),code in raw.items():
            h=(a*x+b*y+c*e)%PRIME
            assert slot[(h//L+salt[h%L])%K]==code
        return a,b,c,L,K,salt,slot
    raise ValueError(('cannot find hash coefficients',W,H,n))

def tree(items,lo=0):
    if len(items)==1:return items[0]
    k=len(items)//2
    return '(bif Nat.ble i '+str(lo+k-1)+' then '+tree(items[:k],lo)+' else '+tree(items[k:],lo+k)+')'

def module(name,imports,lines,cost=0):
    FILES[name] = list(imports),list(lines),cost
    ORDER.append(name)

def write_module(name):
    imports,lines,cost = FILES[name]
    src=['import '+x for x in dict.fromkeys(imports)]
    src+=['','namespace '+NS,'','set_option maxRecDepth 8192','set_option maxHeartbeats 0','']
    src+=lines
    src+=['','end '+NS,'']
    Path(name+'.lean').write_text('\n'.join(src))
    MANIFEST.append((name,cost))

def lookup(name,seq,bits):
    vals=[sum(x<<(bits*j) for j,x in enumerate(seq[i:i+1024])) for i in range(0,len(seq),1024)]
    r=['def '+name+str(i)+' : Nat := '+tag(x) for i,x in enumerate(vals)]
    r.append('def '+name+' ('+('_' if len(vals)==1 else 'i')+' : Nat) : Nat := '+tree([name+str(i) for i in range(len(vals))]))
    return r

def table_files(label,W,H,groups):
    packs=[]
    defs=[]
    for g,values in enumerate(groups):
        defs.append('def card'+label+'_'+str(g)+' : Card := ⟨'+','.join(map(tag,values))+'⟩')
        if len(defs)>=(24 if label in ('P1','P2') else 64) or g+1==len(groups):
            pack='RibbonCards'+label+'_'+str(len(packs))
            module(pack,['RibbonMemo'],defs)
            packs.append(pack)
            defs=[]
    a,b,c,l,k,salts,slots=mapping(groups,W,H)
    lines=['def get'+label+' ('+('_' if len(groups)==1 else 'i')+' : Nat) : Card := '+
        tree(['card'+label+'_'+str(i) for i in range(len(groups))])]
    lines+=lookup('salt'+label,salts,16)
    lines+=lookup('slot'+label,slots,32)
    lines.append('def bag'+label+' : Deck := ⟨'+str(W)+','+str(H)+','+str(len(groups))+
        ',get'+label+',table '+' '.join(map(str,[a,b,c,l,k]))+' salt'+label+' slot'+label+
        ','+str(max(t[3].bit_count() for t in groups))+'⟩')
    module('RibbonBook'+label,packs,lines)
    if len(packs)==1 and label!='P1':
        bundle(packs+['RibbonBook'+label])

def emit_leg(sign,stage,groups):
    label=('P' if sign else 'N')+str(stage)
    W,H=SHAPES[stage]
    pos=sign ^ bool(stage%2)
    imports=['RibbonMemo']
    if stage:
        imports.append('RibbonBook'+label)
        d='bag'+label
    else:d='initial'
    if not sign and stage==4: t='2,0,empty.accepts'
    elif stage==7: t='6,0,stencil true'
    else:
        nl=label[0]+str(stage+1)
        imports.append('RibbonBook'+nl)
        t='bag'+nl+'.W,bag'+nl+'.H,bag'+nl+'.accepts'
    lines=['def leg'+label+' : Leg := ⟨'+d+','+boolean(stage%2==0)+','+boolean(pos)+','+t+'⟩']
    for g,_ in enumerate(groups):
        idx=label+'_'+str(g)
        lines+=['def batch'+idx+' : Batch := leg'+label+'.group '+str(g),
                'def sink'+idx+' : Finish := leg'+label+'.finish '+str(g)]
    module('RibbonLeg'+label,imports,lines)
    return label

def section(names):
    if len(names)==1:return '(Leg.single '+names[0]+')'
    k=len(names)//2
    return '(Leg.join '+section(names[:k])+' '+section(names[k:])+')'

def task(label,g,idx,jobs):
    f,state,children,budget=jobs[idx]
    pref=label+'_'+str(g)
    name=pref+'_'+str(idx)
    c='.nil'
    for h in reversed(children):
        c='(.cons proof'+pref+'_'+str(h)+' '+c+')'
    k='(by decide +kernel)'
    if state is None:
        body=('Leg.resume '+c+' '+k+' '+k) if children else ('by unfold Leg.pass; decide +kernel')
        return ['theorem hit'+pref+' : leg'+label+'.pass '+str(g)+' := '+body]
    body=('combine '+c+' '+k) if children else ('by unfold Proven; decide +kernel')
    return ['def job'+name+' : Job := ⟨'+','.join(map(tag,state))+'⟩',
            'theorem proof'+name+' : Proven batch'+pref+' sink'+pref+' '+str(f)+' job'+name+' := '+body]

def points(sign,data):
    for stage,(groups,_) in enumerate(data):
        if stage:
            table_files(('P' if sign else 'N')+str(stage),*SHAPES[stage],groups)
    for stage,(groups,jobs) in enumerate(data):
        label=emit_leg(sign,stage,groups)
        yield label,jobs

TARGET = 220000
def bundle(part):
    # Concatenate only dependency-ordered groups whose internal names
    # occur nowhere in the import list of an outside module.
    assert ORDER[-len(part):]==part
    del ORDER[-len(part):]
    imports=[]
    lines=[]
    cost=0
    for m in part:
        ii,ll,c=FILES[m]
        imports.extend(i for i in ii if i not in part)
        lines.extend(ll)
        cost+=c
    module(part[-1],imports,lines,cost)

def proof_files(label,records):
    # Checkpoint at subtrees. The parent kernel recomputes each cut:
    # unregistered continuations go to ordinary full recursion.
    origin='RibbonLeg'+label
    owner={}
    visible=[]
    names=[]
    pieces=[]
    cost=0
    def flush():
        if not pieces:return
        name='RibbonProof'+label+'_'+str(len(visible)).zfill(3)
        imports=[origin]
        lines=[]
        points=0
        for g,i in pieces:
            jobs=records[g]
            for child in jobs[i][2]:
                mod=owner[g,child]
                if mod!=name: imports.append(mod)
            lines.extend(task(label,g,i,jobs))
            if label in ('P2','N2') and jobs[i][1] is None:
                lines.append('#check hit'+label+'_'+str(g))
            if jobs[i][1] is None:
                names.append('hit'+label+'_'+str(g))
            owner[g,i]=name
            points+=jobs[i][3]
        module(name,imports,lines,points)
        visible.append(name)
        pieces.clear()
    for g,jobs in enumerate(records):
        for i,(_,state,children,budget) in enumerate(jobs):
            cap=41000 if label=='P1' and not visible else TARGET
            # High-population short cards can create a larger transient
            # allocation than long thin ones at the same trial weight.
            if label in ('P2','N2'):cap=59000
            if cost+budget>cap or len(pieces)>=200:
                flush()
                cost=0
            pieces.append((g,i))
            cost+=budget
    flush()
    assert len(names)==len(records)>0
    t='leg'+label
    lines=['theorem done'+label+' : '+t+'.d.Cleared '+t+'.z '+t+'.pos '+t+'.W '+t+'.H '+t+'.sink :=',
           '  Leg.close '+section(names)+' (by decide +kernel)']
    module('RibbonDone'+label,visible,lines)
    if len(visible)==1:
        bundle([origin,visible[0],'RibbonDone'+label])

def finalize():
    p='(.terminal doneP7)'
    for i in reversed(range(7)):p='(.forward doneP'+str(i)+' '+p+')'
    n='(.vacuous (d:=empty) (by decide))'
    for i in reversed(range(5)):
        e='(e:=empty) ' if i==4 else ''
        n='(.forward '+e+'doneN'+str(i)+' '+n+')'
    lines=['theorem negative : Route true false initial 8 := '+n,
           'theorem positive : Route true true initial 8 := '+p,
           'theorem checked : Eight := eight negative positive',
           '#print axioms negative',
           '#print axioms positive',
           '#print axioms checked']
    module('RibbonCertificate',['RibbonDoneP'+str(i) for i in range(8)]+
        ['RibbonDoneN'+str(i) for i in range(5)],lines)
    seen={'RibbonMemo'}
    for m in ORDER:
        assert m not in seen and all(i in seen for i in FILES[m][0])
        write_module(m)
        seen.add(m)
    Path('modules.txt').write_text('\n'.join(ORDER)+'\n')
    Path('cost.txt').write_text(''.join('%s %d\n'%item for item in MANIFEST))

def build(sign):
    data = plan(sign,True)
    for label,jobs in points(sign,data):
        proof_files(label,jobs)

if __name__=='__main__':
    build(True)
    build(False)
    finalize()

