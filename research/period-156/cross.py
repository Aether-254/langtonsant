# python3 cross.py DIR a b P...: word lists of sweep and strip for drift (a,-b), any periodic background, must be equal.
import sys,subprocess
d,a,b=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); bad=0
canon=lambda w:min(w[i:]+w[:i] for i in range(len(w)))
# strip writes 0 for white (right turn), 1 for black. (1,-3) turned by 90 degrees is (3,1).
sa,sb=(a,-b) if a>=b else (b,a)
for P in map(int,sys.argv[4:]):
    s=subprocess.run([d+'/strip',str(sa),str(sb),str(P),'--free','--list'],capture_output=True,text=True).stdout
    assert s.rstrip().endswith('COMPLETE')
    S={canon(l.split()[1]) for l in s.split('\n') if l.startswith('CYC')}
    res=[]
    for CF,o in ((P//2,['--stage',P//4,'--stage',P//2-3]),(P*27//50,['--bound',P*3//5,'--stage',P//5,'--stage',P*3//10,'--stage',P*2//5])):
        t=subprocess.run([str(x) for x in [d+'/sweep',a,b,P,CF,'--free','--words','--nomerge',*o]],capture_output=True,text=True).stdout
        assert 'COMPLETE' in t,t[-300:]
        res.append({canon(l.split()[1].translate({82:48,76:49})) for l in t.split('\n') if l.startswith('WORD')})
    T=res[0]; ok=res[0]==S==res[1]
    bad+=not ok; print('drift',(a,-b),'P',P,'strip',len(S),'sweep',*map(len,res),'EQUAL' if ok else 'DIFFERENT',flush=True)
print('FAILURES',bad)
