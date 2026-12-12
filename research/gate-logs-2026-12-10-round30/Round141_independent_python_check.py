RIGHT=lambda d:(d+1)%4; LEFT=lambda d:(d+3)%4
turn=lambda black,d: LEFT(d) if black else RIGHT(d)
MOVES={0:(0,1),1:(1,0),2:(0,-1),3:(-1,0)}
import sys; sys.setrecursionlimit(10000)

def run(board,pos,d,N):
    """produce positions 0..N and arcs at steps 0..N-1"""
    b=dict(board); P=[pos]; arcs=[]
    for t in range(N):
        c=b.get(pos,False)
        d=turn(c,d); b[pos]=not c
        dx,dy=MOVES[d]; nxt=(pos[0]+dx,pos[1]+dy)
        arcs.append((pos,nxt)); pos=nxt; P.append(pos)
    return P,arcs

def SameEdge(a,b):
    return (a==b) or (a[0]==b[1] and a[1]==b[0])

def rUsedUpTo(board,pos,d,N):
    P,arcs=run(board,pos,d,N)
    V=len(set(P))                       # distinct positions in [0..N]
    E=len({arcs[i] if arcs[i][0]<=arcs[i][1] else (arcs[i][1],arcs[i][0]) for i in range(N)})
    return (E+1-V) if E+1>=V else 0, E, V

boards={
 'blank':({},(0,0)),
 'sb':({(0,0):True},(0,0)),
 'tb':({(1,0):True,(2,0):True},(0,0)),
 'tbd':({(0,0):True,(1,1):True},(0,0)),
}
claim={'blank':15,'sb':16,'tb':23,'tbd':16}
for name,(bd,pos) in boards.items():
    vals={N:rUsedUpTo(bd,pos,0,N)[0] for N in range(0,26)}
    T=next((N for N in range(0,26) if vals[N]==4),None)
    print(f"{name:6s} T={T} claim={claim[name]} match={T==claim[name]}  "
          f"r(T-1)={vals[T-1] if T else None} r(T)={vals[T] if T else None}  "
          f"N=12..16:{[vals[n] for n in range(12,17)]}")
