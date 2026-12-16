#!/usr/bin/env python3
"""Generate an exhaustive axiom audit or verify its output."""
from pathlib import Path
import argparse
import hashlib
import re


def reports():
    modules = Path('Order.txt').read_text().splitlines()
    if len(modules) != 20 or len(set(modules)) != 20:
        raise SystemExit('bad module order')
    if sorted(m+'.lean' for m in modules) != sorted(
            ln.split('  ')[1] for ln in Path('Generated.sha256').read_text().splitlines()):
        raise SystemExit('incomplete generated roster')
    names = []
    for m in modules+['BasinConeCertified']:
        ns = []
        for line in Path(m+'.lean').read_text().splitlines():
            if line.startswith('namespace '):
                ns.append(line.split()[1])
            elif line.startswith('end '):
                if ns.pop() != line.split()[1]:
                    raise SystemExit('namespace mismatch: '+m)
            elif line.startswith(('theorem ','lemma ')):
                names.append('.'.join(ns+[line.split()[1]]))
        if ns:
            raise SystemExit('unfinished namespace: '+m)
    if len(names) != len(set(names)) or len(names) != 338:
        raise SystemExit('unexpected declaration set')
    return names


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--check', type=Path, help='verify this audit log')
    ap.add_argument('--audit', type=Path, default=Path('AuditBasinConeCertified.lean'))
    args = ap.parse_args()
    names = reports()
    src = 'import BasinConeCertified\n\n'+''.join('#print axioms '+n+'\n' for n in names)
    if not args.check:
        args.audit.write_text(src)
        print(len(names), 'declarations')
        return
    if src != args.audit.read_text():
        raise SystemExit('stale audit source')
    lines = re.sub(r'\n +',' ',args.check.read_text()).splitlines()
    if len(lines)!=len(names):
        raise SystemExit('missing or extra audit lines')
    for name,line in zip(names,lines):
        rest = line.removeprefix("'"+name+"' ")
        if rest == line:
            raise SystemExit('unexpected declaration: '+line)
        if rest == 'does not depend on any axioms':
            continue
        match = re.fullmatch(r'depends on axioms: \[(.+)\]',rest)
        if not match or set(match.group(1).split(', '))-{'propext','Classical.choice','Quot.sound'}:
            raise SystemExit('unexpected axiom: '+line)
    digest=hashlib.sha256(('\n'.join(lines)+'\n').encode()).hexdigest()
    print(len(lines),digest)


if __name__=='__main__':
    main()
