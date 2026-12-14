#!/usr/bin/env python3
"""Resume a bounded kernel-only build of a make_table.py proof tree.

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
ap.add_argument("--phase",choices=["support","all"],default="all")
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


def epoch(graph=False):
    # Lean reports the real transitive import graph; do not trust timestamps
    # or a guessed list of modules. The toolchain is keyed by its version.
    probe=logs/"Dependencies.lean"
    more="import FourteenQuick\nimport FourteenControlRaise\n" if graph else ""
    probe.write_text(more+"""import FourteenBook
import FourteenTableShard
import FourteenBinaryNat
import FourteenFastPattern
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
    if not any(p.name=="FourteenBook.olean" for p in paths):
        raise RuntimeError("checker dependency discovery failed")
    deps=[(p.name,digest_file(p)) for p in paths]
    encoded=json.dumps([version,deps],separators=(",",":")).encode()
    return hashlib.sha256(encoded).hexdigest()


def module_deps(p):
    import re
    src=p.read_text(encoding="utf-8")
    a=[Path(name+".lean") for name in re.findall(r"^import +([A-Za-z0-9_]+)",src,re.M)]
    blobs=[Path(path) for path in re.findall(r'natLE% +"([^"]+)"',src)]
    return [q for q in a if q.is_file()],blobs


def build(p):
    if stop.is_set():
        return
    m=p.stem
    out=Path(m+".olean")
    logfile=logs/(m+".txt")
    done=logs/(m+".json")
    digest=digest_file(p)
    src,blobs=module_deps(p)
    deps=[(str(q),digest_file(q.with_suffix(".olean"))) for q in src]
    deps.extend((str(q),digest_file(q)) for q in blobs)
    dep_hash=hashlib.sha256(json.dumps(deps,separators=(",",":")).encode()).hexdigest()
    if done.exists() and out.is_file():
        old=json.loads(done.read_text(encoding="utf-8"))
        if (old.get("epoch")==dependency_epoch and old.get("imports")==dep_hash and old["sha256"]==digest
                and old["compiler"]==version and old["result"]==digest_file(out)):
            return
    while meminfo()<args.reserve:
        if stop.wait(2):
            return
    notify(f"START {m}")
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
                if peak>(args.memory+32)*1024:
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
    report={"imports":dep_hash,"compiler":version,"epoch":dependency_epoch,"sha256":digest,"result":digest_file(out),"seconds":elapsed,"peak_KiB":peak}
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



dependency_epoch=epoch()
notify("epoch "+dependency_epoch)
if args.phase in {"support","all"}:
    data=[Path(f"Fourteen{s}Binary.lean") for s in ["High","Low","Pattern"]]
    stage("data",data,args.jobs)
    tags=["HighTrim","HighBase","HighMove","HighLift","HighMark","Pat",
          "LowTrim","LowBase","LowMove","LowLift","LowMark"]
    shards=[sorted(root.glob(f"Fourteen{s}[0-9][0-9][0-9][0-9].lean")) for s in tags]
    shards=[[Path(p.name) for p in xs] for xs in shards]
    jobs=[xs[i] for i in range(max(map(len,shards))) for xs in shards if i<len(xs)]
    stage("support-proofs",jobs,args.jobs)
    stage("support-totals",[Path("Fourteen"+t+"Result.lean") for t in tags],args.jobs)
    stage("support-final",[Path("Fourteen"+t+"Checked.lean") for t in ["High","Low","Pattern"]],args.jobs)

if args.phase=="all":
    dependency_epoch=epoch(graph=True)
    notify("graph epoch "+dependency_epoch)
    phases=json.loads(Path("graph.json").read_text(encoding="utf-8"))
    for key,files in phases:
        stage(key,[Path(p+".lean") for p in files],args.jobs)

