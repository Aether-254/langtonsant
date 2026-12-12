#!/usr/bin/env python3
"""Run independent, bounded kernel jobs, keyed by exact source/dependency hashes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

p=argparse.ArgumentParser()
p.add_argument("--jobs",choices=[1,2],default=1,type=int)
a=p.parse_args()
root=Path.cwd()
env=dict(os.environ,LEAN_NUM_THREADS="1",
         LEAN_PATH=str(root)+os.pathsep+os.environ.get("LEAN_PATH",""))
v=subprocess.check_output(["lean","--version"],env=env,text=True).strip()
assert "version 4.36.0," in v
logs=Path("proof-logs"); logs.mkdir(exist_ok=True)
def digest(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def dh(xs):return hashlib.sha256(json.dumps(xs,separators=(",",":")).encode()).hexdigest()
def build(n,epoch):
    src=Path(n+".lean"); out=Path(n+".olean")
    log=logs/(n+".txt"); stamp=logs/(n+".json")
    key=dh([v,epoch,digest(src)])
    if out.exists() and stamp.exists() and stamp.read_text()==json.dumps([key,digest(out)]):
        return
    t=time.monotonic()
    with log.open("w") as f:
        status=subprocess.run(["lean","-j1","-M1450","-DwarningAsError=true","-o",str(out),str(src)],env=env,stdout=f,stderr=subprocess.STDOUT)
    s=log.read_text()
    if status.returncode or "sorryAx" in s or "ofReduceBool" in s:
        raise RuntimeError(f"{n} failed\n{s[-2200:]}")
    stamp.write_text(json.dumps([key,digest(out)]))
    print(f"{n} checked in {time.monotonic()-t:.2f}s",flush=True)
probe=logs/"Deps.lean"
probe.write_text("""import AxialNinePair
import Lean
open Lean
run_meta do
  for n in (← getEnv).header.moduleNames do
    IO.println s!"dep {(← findOLean n)}"
""")
resolved=subprocess.check_output(["lean","-j1",str(probe)],env=env,text=True)
prefix=Path(subprocess.check_output(["lean","--print-prefix"],env=env,text=True).strip()).resolve()
deps=[]
for l in resolved.splitlines():
    if l.startswith("dep "):
        f=Path(l[4:]).resolve()
        if not f.is_relative_to(prefix/"lib"/"lean"):
            deps.append([f.name,digest(f)])
de=dh(deps)
data=Path("data.txt").read_text().splitlines()
chunks=Path("chunks.txt").read_text().splitlines()
with ThreadPoolExecutor(max_workers=a.jobs) as ex:
    list(ex.map(lambda n:build(n,de),data[:-1]))
build(data[-1],dh([de]+[digest(n+".olean") for n in data[:-1]]))
ce=dh([de]+[digest(n+".olean") for n in data])
with ThreadPoolExecutor(max_workers=a.jobs) as ex:
    list(ex.map(lambda n:build(n,ce),chunks))
if Path("AxialNineFinal.lean").exists():
    build("AxialNineFinal",dh([ce]+[digest(n+".olean") for n in chunks]))
    print((logs/"AxialNineFinal.txt").read_text(),end="")
