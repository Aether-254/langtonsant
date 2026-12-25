# python3 cross_walk.py DIR a b P...: word lists of walk (plain time-ordered search from the definition) and sweep must be equal.
import sys,subprocess
d,a,b=sys.argv[1:4]; bad=0
def W(*x):
    o=subprocess.run([str(y) for y in x],capture_output=True,text=True).stdout; assert 'COMPLETE' in o,o[-200:]
    return {l.split()[1] for l in o.split('\n') if l.startswith('WORD')}
for P in map(int,sys.argv[4:]):
    A=W(d+'/walk',a,b,P); T=W(d+'/sweep',a,b,P,P*27//50,'--free','--words','--nomerge','--bound',P*3//5,'--stage',P//5,'--stage',P*3//10,'--stage',P*2//5)
    bad+=A!=T; print('drift (%s,-%s)'%(a,b),'P',P,'walk',len(A),'sweep',len(T),'EQUAL' if A==T else 'DIFFERENT',flush=True)
print('FAILURES',bad)
