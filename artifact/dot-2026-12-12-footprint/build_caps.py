#!/usr/bin/env python3
"""Check all cap chunks and final proof in a generated cap-proof directory."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
from subprocess import run, check_output, STDOUT
from threading import Lock, Event
import time

ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--jobs',type=int,choices=(1,2,3),default=2)
args=ap.parse_args()
env=dict(os.environ, LEAN_NUM_THREADS='1',
         LEAN_PATH=(str(Path.cwd())+os.pathsep+os.environ.get('LEAN_PATH','')).rstrip(os.pathsep))
version=check_output(['lean','--version'],env=env,text=True).strip()
assert 'version 4.36.0,' in version
logs=Path('logs')
logs.mkdir(exist_ok=True)
files=sorted(Path('.').glob('FootprintChunk*.lean'))
assert len(files)==922
lock=Lock()
stop=Event()

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def epoch():
    # Fingerprint the actual dependency graph, including the complete
    # dictionary proof behind CertifiedWidthTen.
    inp="""import RosterDictData
import TenCapFast
import CertifiedWidthTen
import Lean
open Lean
run_meta do
  for n in (← getEnv).header.moduleNames do
    IO.println s!"dep {(← findOLean n)}"
"""
    p=logs/'Dependencies.lean'
    p.write_text(inp,encoding='utf-8')
    raw=check_output(['lean','-j1',str(p)],env=env,text=True)
    prefix=Path(check_output(['lean','--print-prefix'],env=env,text=True).strip()).resolve()
    deps=[]
    for line in raw.splitlines():
        if not line.startswith('dep '): continue
        d=Path(line[4:]).resolve()
        if d.is_relative_to(prefix/'lib'/'lean'): continue
        deps.append(d)
        deps.extend(f for f in d.parent.glob(d.name+'.*') if f.suffix in {'.private','.server'})
    if not any(x.name=='CertifiedWidthTen.olean' for x in deps):
        raise RuntimeError('incomplete transitive dependency graph')
    data=[(x.name,digest(x)) for x in sorted(set(deps))]
    return sha256(json.dumps([version,data]).encode()).hexdigest()

def check(p,ep):
    if stop.is_set(): return
    out=p.with_suffix('.olean')
    lp=logs/(p.stem+'.log')
    receipt=logs/(p.stem+'.json')
    source=digest(p)
    if receipt.exists() and out.exists():
        a=json.loads(receipt.read_text())
        if (a['source'],a['product'],a['epoch'])==(source,digest(out),ep): return
    started=time.monotonic()
    with lp.open('w') as f:
        r=run(['lean','-j1','-M1450','-DwarningAsError=true','-o',str(out),str(p)],stdout=f,stderr=STDOUT,timeout=90,env=env)
    s=lp.read_text()
    if r.returncode or 'sorryAx' in s or 'ofReduceBool' in s:
        stop.set()
        raise RuntimeError(str(p)+' '+str(r.returncode)+' '+s)
    with lock:
        receipt.write_text(json.dumps({'source':source,'product':digest(out),'epoch':ep})+'\n')
        with (logs/'progress.log').open('a') as f:
            print(datetime.now(timezone.utc).isoformat(timespec='seconds'),p.stem,round(time.monotonic()-started,2),file=f,flush=True)

ep=epoch()
with ThreadPoolExecutor(max_workers=args.jobs) as e:
    list(e.map(lambda p:check(p,ep),files))
assert epoch()==ep, 'dependencies changed during verification'
final_epoch=sha256((ep+''.join(digest(p)+digest(p.with_suffix('.olean')) for p in files)).encode()).hexdigest()
check(Path('FootprintFinal.lean'),final_epoch)
print((logs/'FootprintFinal.log').read_text())
