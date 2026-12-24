exec(open('go.py').read().split('import collections')[0])
import json
s=json.load(open('small.json'))
jobs=[('B27',C27,s['27'][2],s['27'][3]),('B57',Q+C27,s['57'][2],s['57'][3]),('B49',C49,s['49'][2],s['49'][3]),('B27_long',C27,[3,4,3,3,0,3],None)]
for name,conc,k,ns in jobs:
    cs=[X(k[i]) if t=='x' else conc for i,t in enumerate('xxxxcx')]
    if ns is None: cs,ns,_,_=tryout('xxxxcx',conc,k,(12,12,12,12,10,10),'')
    f,e=check(cs,ns,16); assert e[-1]==0
    B={p for p,c in f.items() if c=='L'}; xs=[p[0] for p in B]+[0]; ys=[p[1] for p in B]+[0]; x0=min(xs);y1=max(ys)
    rows=[''.join('X' if (x,y) in B else '.' for x in range(x0,max(xs)+1)) for y in range(y1,min(ys)-1,-1)]
    open(name+'.txt','w').write('%d %d 0\n'%(y1,-x0)+'\n'.join(rows)+'\n')
    json.dump({'walls':ns,'grow':grow(cs),'corners':cs,'new_black_per_lap':e},open(name+'.json','w'),indent=1)
    print(name,'black',len(B),'box',len(rows[0]),'x',len(rows),'ant row,col,dir',y1,-x0,0,'walls',ns,'grow',grow(cs),'corner lens',[len(c) for c in cs])
