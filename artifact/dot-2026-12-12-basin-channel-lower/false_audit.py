#!/usr/bin/env python3
"""Check every generated axiom report in order, failing on unexpected text."""
import re
from pathlib import Path
from false_pack import targets
def check(path):
    lines=Path(path).read_text().splitlines()
    names=targets()
    if len(lines)!=len(names):
        raise ValueError(f'{path}: got {len(lines)}, expected {len(names)} reports')
    allowed={'propext','Quot.sound','Classical.choice'}
    for n,line in zip(names,lines):
        a=re.fullmatch("'"+re.escape(n)+"' depends on axioms: "+r"\[([^\]]*)\]",line)
        if a and set(a[1].split(', '))<=allowed:continue
        if line=="'"+n+"' does not depend on any axioms":continue
        raise ValueError(f'{n}: unexpected report: '+line)
    print('lower-only:',len(names),'standard reports')
if __name__=='__main__':
    import sys
    check(sys.argv[1])
