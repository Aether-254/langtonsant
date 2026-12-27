# Replays with the separate simulator verify_mover.py: U5 + D4 at six distances, and the boards in results/collide2.txt and collide_deep.txt. Run in this directory.
# U11 + D4 was checked in the same way at eight distances.
import sys,re; sys.path.insert(0,'.'); import verify_mover as v
ROW=v.WALLS['V'][0]
def cols(n): q=[l.split() for l in open('pieces.txt') if l.split()[0]==n][0]; return int(q[1]),int(q[2]),[int(z)<<(8-int(q[3])-1) for z in q[4].split(',')]
def wall(x,ph,y): return {(x,y-j) for j,r in enumerate(ROW) if r[(x-ph)%4]=='X'}
def show(t,h,e): print(t,e,'laps',len(h),'breaks right',[z[0] for z in h][::6],'left',[z[1] for z in h][::6],'steps',[z[2] for z in h][-6:],flush=True)
dU,yU,cU=cols('p38'); dD,yD,cD=cols('p9'); L=560
for gap in range(56,80):
    xU=-gap-len(cU)
    if (dD-xU)%4!=1: continue
    b=set()
    for x in range(-L,L):
        if 0<=x<len(cD): b|={(x,k-8) for k in range(26) if cD[x]>>k&1}
        elif xU<=x<xU+len(cU): b|={(x,yD+k-8) for k in range(26) if cU[x-xU]>>k&1}
        else: b|=wall(x,0,0) if x>0 else wall(x,dD,yD) if x>xU else wall(x,dD+dU,yD+yU)
    h,e=v.laps_of('V',b,42,L); show(f'U5+D4 gap {gap}',h,e)
    if e=='ok': tops=[max(y for x,y in h[-1][4] if s<=x<s+40) for s in (-200,100)]; print('  rise of the wall from right to left',tops[0]-tops[1])
for l in [l for f in ('collide2.txt','collide_deep.txt','collide_deep_example.txt') for l in open('results/'+f)]:
    m=re.search(r'x (.*?) :: (\S+) then (\S+) .*left (\d) (-?\d+) right (\d) from (-?\d+) columns \[(.+)\]',l)
    if not m: continue
    base=70 if 'BOARD70' in l else 14; lo=int(m[7]); c=[int(z) for z in m[8].split(',')]; best=0
    for off in range(4):
        b=set()
        for x in range(-L,L):
            if 0<=x-lo<len(c): b|={(x,k-base) for k in range(110) if c[x-lo]>>k&1}
            else: b|=wall(x,int(m[6])+off,0) if x>=lo else wall(x,int(m[4])+off,int(m[5]))
        h,e=v.laps_of('V',b,42,L)
        if e=='ok': show(f'{m[1]} from {m[2]}+{m[3]} offset {off}',h,e); best=1
    if not best: print('NOT CONFIRMED',m[1])
