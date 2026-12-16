#!/usr/bin/env python3
"""Check the aggregate wrapper's complete ordered axiom audit."""
from pathlib import Path
from hashlib import sha256
import re, sys

modules = 'BasinLaceTree556 BasinLaceTree577 BasinLaceTree677 BasinLaceCertified'.split()
names = []
for m in modules:
    ns = []
    for line in Path(m+'.lean').read_text().splitlines():
        if line.startswith('namespace '):
            ns.append(line.split()[1])
        elif line.startswith('end '):
            if ns.pop() != line.split()[1]:
                raise SystemExit('namespace mismatch in '+m)
        elif line.startswith(('theorem ','lemma ')):
            names.append('.'.join(ns+[line.split()[1]]))
    if ns:
        raise SystemExit('unfinished namespace in '+m)
if not names or len(names)!=len(set(names)):
    raise SystemExit('bad declaration list')
audit = ''.join('#print axioms '+n+'\n' for n in names)
wrapper = Path(modules[-1]+'.lean').read_text()
if sys.argv[1]=='--emit':
    print(audit,end='')
    raise SystemExit
if not wrapper.endswith(audit) or wrapper.count('#print axioms')!=len(names):
    raise SystemExit('unexpected or incomplete audit source')
lines = re.sub(r'\n +',' ',Path(sys.argv[1]).read_text()).splitlines()
if len(lines)!=len(names):
    raise SystemExit('missing or extra audit output')
for name,line in zip(names,lines):
    rest = line.removeprefix("'"+name+"' ")
    if rest == line:
        raise SystemExit('unexpected declaration: '+line)
    if rest=='does not depend on any axioms':
        continue
    m=re.fullmatch(r'depends on axioms: \[(.+)\]',rest)
    if not m or set(m.group(1).split(', '))-{'propext','Classical.choice','Quot.sound'}:
        raise SystemExit('unexpected axiom: '+line)
print(len(lines),sha256(('\n'.join(lines)+'\n').encode()).hexdigest())
