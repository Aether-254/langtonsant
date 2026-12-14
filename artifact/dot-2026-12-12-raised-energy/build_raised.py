#!/usr/bin/env python3
"""Resume a bounded kernel-only build of a make_raised.py proof tree.

Invoke from the directory containing the generated .lean files. LEAN_PATH
must include the already built checker modules. No project files are
modified. Only build products and logs are written below this directory.
"""
import argparse
import concurrent.futures as cf
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import threading
import time

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("--jobs", type=int, choices=[1, 2], default=1)
ap.add_argument("--memory", type=int, default=1380, help="MiB per lean invocation")
ap.add_argument("--reserve", type=int, default=2800, help="global free MiB reserve")
args = ap.parse_args()
if args.memory < 256 or args.reserve < 0:
    ap.error("invalid memory bounds")
root=Path.cwd()
logs=Path("proof-logs")
logs.mkdir(exist_ok=True)
env=dict(os.environ, LEAN_NUM_THREADS="1",
         LEAN_PATH=str(root)+os.pathsep+os.environ.get("LEAN_PATH",""))
env["LEAN_PATH"]=env["LEAN_PATH"].rstrip(os.pathsep)
version=subprocess.check_output(["lean","--version"],env=env,text=True).strip()
if "version 4.36.0," not in version:
    raise RuntimeError(version)
lock=threading.Lock()
stop=threading.Event()


def notify(s):
    now=datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")
    with lock:
        with (logs/"progress.log").open("a",encoding="utf-8") as f:
            print(now,s,file=f,flush=True)


def meminfo():
    try:
        m=Path("/proc/meminfo").read_text(encoding="ascii")
        return int(next(l for l in m.splitlines() if l.startswith("MemAvailable:")).split()[1])//1024
    except (OSError,StopIteration,ValueError):
        return 1000000


def digest_file(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def epoch():
    # Lean reports the real transitive import graph; do not trust timestamps
    # or a guessed list of modules. The toolchain is keyed by its version.
    probe=logs/"Dependencies.lean"
    probe.write_text("""import TwelveRaisedGlue
import TwelveEnergyFinal
import Lean
open Lean
run_meta do
  for n in (← getEnv).header.moduleNames do
    IO.println s!"dep {(← findOLean n)}"
""",encoding="utf-8")
    probe_run=subprocess.run(["lean","-j1","-M"+str(max(args.memory,2250)),str(probe)],env=env,
                             stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if probe_run.returncode: raise RuntimeError(probe_run.stdout[-1600:])
    deps=probe_run.stdout
    prefix=Path(subprocess.check_output(["lean","--print-prefix"],env=env,text=True).strip()).resolve()
    paths=[]
    for line in deps.splitlines():
        if line.startswith("dep "):
            p=Path(line[4:]).resolve()
            if not p.is_relative_to(prefix/"lib"/"lean"):
                paths.append(p)
                paths.extend(f for f in p.parent.glob(p.name+".*") if f.suffix in {".private",".server"})
    if not any(p.name=="TwelveRaisedCheck.olean" for p in paths):
        raise RuntimeError("checker dependency discovery failed")
    paths.extend(data+[Path("TwelveRaisedLookup.lean")])
    deps=[(p.name,digest_file(p)) for p in paths]
    encoded=json.dumps([version,deps],separators=(",",":")).encode()
    return hashlib.sha256(encoded).hexdigest()


def build(p):
    if stop.is_set():
        return
    m=p.stem
    out=Path(m+".olean")
    logfile=logs/(m+".txt")
    done=logs/(m+".json")
    digest=digest_file(p)
    if done.exists() and out.is_file():
        old=json.loads(done.read_text(encoding="utf-8"))
        if (old.get("epoch")==dependency_epoch and old["sha256"]==digest
                and old["compiler"]==version and old["result"]==digest_file(out)):
            return
    while meminfo()<args.reserve:
        if stop.wait(2):
            return
    start=time.monotonic()
    peak=0
    with logfile.open("w",encoding="utf-8") as f:
        proc=subprocess.Popen(["lean","-j1",f"-M{args.memory}","-DwarningAsError=true",
                              "-o",str(out),str(p)],env=env,stdout=f,stderr=subprocess.STDOUT)
        while proc.poll() is None:
            try:
                status=Path(f"/proc/{proc.pid}/status").read_text(encoding="ascii")
                peak=max(peak,int(next(l for l in status.splitlines() if l.startswith("VmRSS:")).split()[1]))
            except (OSError,StopIteration,ValueError):
                pass
            try:
                if peak>1450*1024:
                    proc.kill()
                proc.wait(timeout=0.3)
            except subprocess.TimeoutExpired:
                pass
    elapsed=time.monotonic()-start
    content=logfile.read_text(encoding="utf-8",errors="replace")
    if proc.returncode or "sorryAx" in content or "ofReduceBool" in content or not out.is_file():
        stop.set()
        msg=f"FAILED {m} code={proc.returncode} sec={elapsed:.3f} peakKiB={peak}"
        notify(msg)
        raise RuntimeError(msg+"\n"+content[-1800:])
    report={"compiler":version,"epoch":dependency_epoch,"sha256":digest,"result":digest_file(out),"seconds":elapsed,"peak_KiB":peak}
    done.write_text(json.dumps(report,sort_keys=True),encoding="utf-8")
    notify(f"OK {m} sec={elapsed:.3f} peakKiB={peak} availableMiB={meminfo()}")


def stage(name,files,workers):
    if not files:
        raise ValueError("no files for "+name)
    notify(f"BEGIN {name} jobs={workers} count={len(files)}")
    with cf.ThreadPoolExecutor(max_workers=workers) as ex:
        for _ in ex.map(build,files):
            pass
    notify(f"END {name}")
    print(name,"done",len(files),flush=True)


data=sorted(Path(".").glob("TwelveRaisedValues*.lean"))+sorted(Path(".").glob("TwelveRaisedTable*.lean"))
chunks=sorted(Path(".").glob("TwelveRaisedChunk*.lean"))
if not Path("TwelveRaisedFinal.lean").is_file():
    raise RuntimeError("expected an exhaustive proof tree with TwelveRaisedFinal.lean")
dependency_epoch=epoch()
notify("epoch "+dependency_epoch)
stage("data",data,args.jobs)
stage("lookup",[Path("TwelveRaisedLookup.lean")],1)
stage("chunks",chunks,args.jobs)
if epoch()!=dependency_epoch:
    raise RuntimeError("dependencies changed during replay; rerun from a stable checkout")
dependency_epoch=hashlib.sha256((dependency_epoch+"".join(
    digest_file(p)+digest_file(p.with_suffix(".olean")) for p in chunks)).encode()).hexdigest()
stage("final",[Path("TwelveRaisedFinal.lean")],1)
print((logs/"TwelveRaisedFinal.txt").read_text(encoding="utf-8"))




