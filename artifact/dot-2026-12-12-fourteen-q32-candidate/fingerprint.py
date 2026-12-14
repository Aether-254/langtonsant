#!/usr/bin/env python3
"""Hash each family with exact relative names, byte sizes and contents."""
from pathlib import Path
import hashlib
import sys

def manifest(root,name,files):
    group=hashlib.sha256()
    n=size=0
    for path in sorted(files):
        data=path.read_bytes()
        rel=path.relative_to(root).as_posix()
        record=f'{rel} {len(data)} {hashlib.sha256(data).hexdigest()}\n'
        group.update(record.encode('utf-8'))
        size+=len(data)
        n+=1
    print(f'{group.hexdigest()}  {name} files={n} bytes={size}')

root=Path(sys.argv[1])
manifest(root,'Lean sources',root.glob('Fourteen*.lean'))
manifest(root,'generated plans',[root/'graph.json',root/'info.json'])
manifest(root,'literals',(root/'data').glob('*.bin'))

