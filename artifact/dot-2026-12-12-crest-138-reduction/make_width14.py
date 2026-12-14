#!/usr/bin/env python3
import argparse
from functools import cache
from pathlib import Path

ROOTS = [('width14Work',11)]
HEADER = 'namespace LangtonsAnt.RankPorts.Vault.Short138.Full14\nopen Packed\n'
PRAGMAS = '''set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t
'''

def generate(tree, out, path_out, small, large):
    out.mkdir(parents=True, exist_ok=True)
    defs = ['import Crest138FullWork', '', HEADER]
    for i,(plan,fuel) in enumerate(ROOTS):
        defs += [f'def u138W14_{i} : Work := {plan}']
    defs += ['end LangtonsAnt.RankPorts.Vault.Short138.Full14', '']
    (out/'Crest138Width14Roots.lean').write_text('\n'.join(defs))
    names = []

    @cache
    def mass(key):
        if key not in tree:
            return 0
        return 90 + sum(cost+mass(key+(i,)) for i,cost in enumerate(tree[key]))

    def diverge(key, expr, external):
        # Parentheses make each fixed root/cut expression a definitionally exact
        # view of the corresponding branch in Work.join and Work.dive.
        def walker(i,j,e,t,ext):
            n=sum(tree[key][k]+mass(key+(k,)) for k in range(i,j))
            if n <= t or i == j:
                if not ext:
                    return 'l'
                name = 'Crest138Width14Job%03d' % len(names)
                names.append((name,n,key[0]))
                body=walker(i,j,e,small,False)
                (out/(name+'.lean')).write_text('import Crest138Width14Roots\n\n'+HEADER+PRAGMAS+
                    f'\ntheorem {name} : ({e}).good :=\n  {body}\n\n'+
                    'end LangtonsAnt.RankPorts.Vault.Short138.Full14\n')
                return name
            if j==i+1:
                if key+(i,) not in tree:
                    return walker(i,j,e,n,ext)
                return '(d '+diverge(key+(i,),f'({e}).step',ext)+')'
            k=(i+j)//2
            a=walker(i,k,f'({e}).take {k-i}',t,ext)
            b=walker(k,j,f'({e}).drop {k-i}',t,ext)
            return f'(b {k-i} {a} {b})'
        return walker(0,len(tree[key]),expr,large if external else small,external)

    proofs=[diverge((i,),f'u138W14_{i}',True) for i in range(1)]
    content=''.join(f'import {n}\n' for n,_,_ in names)+'\n'+HEADER+PRAGMAS+'\n'
    for i,body in enumerate(proofs):
        content+=f'theorem root_138FullW14_good{i} : u138W14_{i}.good :=\n  {body}\n\n'
    content+='end LangtonsAnt.RankPorts.Vault.Short138.Full14\n'
    (out/'Crest138Width14AllJobs.lean').write_text(content)
    path_out.write_text(''.join(f'{n} {cost} {tag}\n' for n,cost,tag in names))
    print(f'{len(tree)} prefixes, {sum(map(len,tree.values()))} matrix checks, {len(names)} jobs')

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=Path('width14-jobs'))
    parser.add_argument('--small', type=int, default=2300)
    parser.add_argument('--large', type=int, default=85000)
    parser.add_argument('--trace', type=Path, default=Path('crest138-full-trace.txt'))
    args=parser.parse_args()
    data={}
    for line in args.trace.read_text().splitlines():
            if line.startswith('T '):
                key,sizes=line[2:].split(';')
                data[(0,)+tuple(map(int,key.split(',')))[1:]]=[int(x)**2+40 for x in sizes.split(',') if x]
    generate(data,args.output,args.output/'order.txt',args.small,args.large)

if __name__ == '__main__':
    main()
