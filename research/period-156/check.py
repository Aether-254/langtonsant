# python3 check.py DIR_WITH_sweep [maxP]: sweep (every option set used for the real runs) against brute force.
import sys,subprocess,itertools
from brute import words
d=sys.argv[1]; mp=int(sys.argv[2]) if len(sys.argv)>2 else 18; bad=0; runs=0; tot=0
def run(a,b,P,CF,*o):
    t=subprocess.run([d+'/sweep',str(a),str(b),str(P),str(CF),'--free','--words',*o],capture_output=True,text=True).stdout
    assert 'COMPLETE' in t,(a,b,P,CF,o,t)
    return {l.split()[1] for l in t.split('\n') if l.startswith('WORD')}
for P in range(4,mp+1,2):
    T=words(P,d)
    for a,b in [(1,1),(1,3),(3,1),(2,2),(3,3),(1,5),(5,1)]:
        want=T.get((a,b),set()); tot+=len(want); res=[]
        for CF in sorted({max(1,P//2-3),P//2,P//2+2,P-3}):
            if not 1<=CF<=P-2: continue
            full=run(a,b,P,CF,'--nomerge'); lb=run(a,b,P,CF,'--nomerge','--bound',str(max(1,P*3//5)),'--stage',str(max(1,P//4)),'--stage',str(max(1,P//2-2))); l0=run(a,b,P,CF,'--nomerge','--lb0')
            m=run(a,b,P,CF,'--stage',str(max(1,P//2-2)))
            runs+=4; ok=full==want and lb==want and l0==want and m<=want and bool(m)==bool(want); bad+=not ok
            if not ok: print('DIFF',a,b,P,CF,len(want),len(full),len(lb),len(l0),len(m))
        print(P,(a,b),len(want),flush=True)
print('runs',runs,'words',tot,'FAILURES',bad)
