"""Entry states: a pose in the steady word plus the squares near the ant that differ from the clean wall and are read later."""
import wallinfo as w
from wallinfo import STEP
top="XX.. ..XX X..X XX..".split(); tex="XX.. X..X .XX. ..XX ..XX .XX. X..X XX..".split()
w.WALLS["48"]=("west",top+tex*3)
R={"V":(32,2,2),"24":(24,1,1),"48":(48,2,4),"line":(20,1,3),"three":(20,1,1),"right":(4,1,1)}
def go(bl,x,y,d,n):
    out=[]
    for _ in range(n):
        b=(x,y) in bl; out.append((x,y,d,b)); bl^={(x,y)}; d=(d+(3 if b else 1))%4; x+=STEP[d][0]; y+=STEP[d][1]
    return out,(x,y,d)
for n,(T,s,r) in R.items():
    way,wall=w.WALLS[n]; P=len(wall[0]); best=None
    for x0 in range(4):
        for y0 in range(-3,4):
            for d0 in range(4):
                clean=w.rows_set(wall,-300,300); bl=set(clean); tr,p=go(bl,x0,y0,d0,12*T)
                wd="".join("L" if t[3] else "R" for t in tr)
                if wd[-T:]!=wd[-2*T:-T] or wd[-T:]!=wd[-4*T:-3*T]: continue
                if abs(p[0])<8: continue
                if (p[0]<0)!=(way=="west"): continue
                known=[z for z in [
                  "LLLLRLRRRRLLLLRLRRRRLRLLLLRRRRLR","LLLLRLLLLRLLRRLRRRRLRRRR","LLLLRLRRRRLRRLRRLRRLLRRRRLLRRLLLLRRLLRLRRRRLRRRR"] if len(z)==T and (z+z).find(wd[-T:])>=0]
                if T not in(4,20) and not known: continue
                if n=="three" and (("LLLLRLLLLRRRRLRRRRLR")*2).find(wd[-T:])<0: continue
                if n=="line" and (("LLLLRLLLLRLRRRRLRRRR")*2).find(wd[-T:])<0: continue
                for i in range(T):
                    diff=bl^clean; b2=set(bl); t2,_=go(b2,*p,8*T); w2="".join("L" if t[3] else "R" for t in t2)
                    pat=sorted((x-p[0],y-p[1]) for x,y in diff&{t[:2] for t in t2})
                    c=(len(pat),w2[:T],p[0]%P,p[1],p[2],pat)
                    if w2[:T]*8==w2 and (best is None or c<best): best=c
                    _,p=go(bl,*p,1)
    print(n,best)
