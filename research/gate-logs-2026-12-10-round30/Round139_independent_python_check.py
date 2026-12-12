from itertools import product
# Direction order matching LangtonsAnt.lean: north=0,east=1,south=2,west=3
RIGHT=lambda d:(d+1)%4
LEFT=lambda d:(d+3)%4
turn=lambda black,d: LEFT(d) if black else RIGHT(d)
MOVES={0:(0,1),1:(1,0),2:(0,-1),3:(-1,0)}
def move(p,d): dx,dy=MOVES[d]; return (p[0]+dx,p[1]+dy)

def posListOf(d,colors):
    ps=[];p=(0,0)
    for c in colors: ps.append(p); nd=turn(c,d); p=move(p,nd); d=nd
    ps.append(p)
    return ps

def realizableL(d,colors):
    ps=posListOf(d,colors); n=len(colors)
    for t in range(n):
        for tp in range(t):
            if ps[tp]==ps[t]:
                if all(ps[tp+1+k]!=ps[t] for k in range(t-tp-1)):
                    if colors[t]==colors[tp]: return False
    return True

def VofL(d,colors):
    ps=posListOf(d,colors)
    return sum(1 for t in range(10) if all(ps[u]!=ps[t] for u in range(t)))
def EofL(d,colors):
    ps=posListOf(d,colors); n=len(colors)
    return sum(1 for t in range(n) if all(ps[u]!=ps[t] or ps[u+1]!=ps[t+1] for u in range(t)))
def rofL(d,c): return EofL(d,c)+1-VofL(d,c) if EofL(d,c)+1>=VofL(d,c) else 0
def revofL(d,c): return 9-EofL(d,c)

bad=[];realiz=0
for d in range(4):
    for bits in product([False,True],repeat=9):
        c=list(bits)
        if realizableL(d,c):
            realiz+=1
            if rofL(d,c)<=1 and revofL(d,c)>=2: bad.append((d,bits))
print("realizable (dir,seq) pairs:",realiz,"of",4*512)
print("BAD cells (rof<=1 & rev>=2):",len(bad))
print("empty-cell claim holds:",len(bad)==0)
# also: how many realizable pairs have rof<=1 at all (non-vacuity of the hypothesis)
sat=sum(1 for d in range(4) for bits in product([False,True],repeat=9)
        if realizableL(d,list(bits)) and rofL(d,list(bits))<=1)
print("realizable pairs with rofL<=1:",sat)
