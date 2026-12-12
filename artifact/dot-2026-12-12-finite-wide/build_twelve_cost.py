#!/usr/bin/env python3
"""Resume a bounded kernel-only build of a make_twelve_cost.py proof tree.

Invoke from the directory containing the generated .lean files. LEAN_PATH
must include TwelvePassage and the original generated TwelveData modules. No project files are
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
ap.add_argument("--jobs", type=int, choices=[1, 2], default=2)
ap.add_argument("--memory", type=int, default=1450, help="MiB per lean invocation")
ap.add_argument("--reserve", type=int, default=1800, help="global free MiB reserve")
ap.add_argument("--stage-only",action="store_true",help="postpone final until TwelveDataFinal exists")
ap.add_argument("--bootstrap",action="store_true",
                help="run one worker until TwelveDataFinal.olean is available")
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
    imports=[l for l in Path("TwelveCostLookup.lean").read_text(encoding="utf-8").splitlines()
             if l.startswith("import ")]
    probe.write_text("\n".join(imports)+"""
import Lean
open Lean
run_meta do
  for n in (← getEnv).header.moduleNames do
    IO.println s!"dep {(← findOLean n)}"
""",encoding="utf-8")
    deps=subprocess.check_output(["lean","-j1",str(probe)],env=env,text=True)
    prefix=Path(subprocess.check_output(["lean","--print-prefix"],env=env,text=True).strip()).resolve()
    paths=[]
    for line in deps.splitlines():
        if line.startswith("dep "):
            p=Path(line[4:]).resolve()
            if not p.is_relative_to(prefix/"lib"/"lean"):
                paths.append(p)
                paths.extend(f for f in p.parent.glob(p.name+".*") if f.suffix in {".private",".server"})
    if not {"TwelveDataLookup.olean","TwelvePassage.olean"} <= {p.name for p in paths}:
        raise RuntimeError("checker dependency discovery failed")
    paths.append(Path("TwelveCostLookup.lean"))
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
                if peak>2200*1024:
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


chunks=sorted(Path(".").glob("TwelveCostChunk*.lean"))
if not Path("TwelveCostFinal.lean").is_file():
    raise RuntimeError("expected an exhaustive proof tree with TwelveCostFinal.lean")
dependency_epoch=epoch()
notify("epoch "+dependency_epoch)
stage("lookup",[Path("TwelveCostLookup.lean")],1)
def base_final():
    return next((Path(q)/"TwelveDataFinal.olean" for q in env["LEAN_PATH"].split(os.pathsep)
                 if (Path(q)/"TwelveDataFinal.olean").is_file()),None)

if args.bootstrap:
    i=0
    notify("BEGIN bootstrap jobs=1")
    while i < len(chunks) and base_final() is None:
        build(chunks[i])
        i+=1
    notify("END bootstrap")
    if i<len(chunks):
        stage("chunks",chunks[i:],args.jobs)
else:
    stage("chunks",chunks,args.jobs)
if epoch()!=dependency_epoch:
    raise RuntimeError("dependencies changed during replay; rerun from a stable checkout")
if args.stage_only:
    print("initial checks complete; rerun without --stage-only after TwelveDataFinal")
else:
    final=base_final()
    if final is None:
        raise RuntimeError("TwelveDataFinal.olean missing")
    dependency_epoch=hashlib.sha256((dependency_epoch+digest_file(final)+"".join(
        digest_file(p)+digest_file(p.with_suffix(".olean")) for p in chunks)).encode()).hexdigest()
    stage("final",[Path("TwelveCostFinal.lean")],1)
    print((logs/"TwelveCostFinal.txt").read_text(encoding="utf-8"))

