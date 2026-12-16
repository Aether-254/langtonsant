"""Check release signatures, reproduce the Phase49Blank overlay, and optionally replay it."""
import argparse, hashlib, os, re, subprocess, sys, tempfile
from pathlib import Path

if sys.flags.optimize:
    raise RuntimeError("Use Python without -O or PYTHONOPTIMIZE")
BASE=Path(__file__).resolve().parent
REPLACED={"MaturePhaseRecovery":4,"FreshPhaseRecovery":14,"HardPhaseRecovery":2,
          "TrailRetrace":2,"Phase49K2_1":1,"Phase49K2":1}

def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()

def pinned(label):
    rows=[]
    for line in (BASE/label).read_text().splitlines():
        sig,fn=line.split("  ")
        assert re.fullmatch(r"[a-f0-9]{64}",sig) and re.fullmatch(r"[\w.-]+",fn)
        rows.append((fn,sig))
    assert len(set(f for f,_ in rows))==len(rows)
    return dict(rows)

def verify_headers(mod,original,generated):
    """Invert the insertions. The resulting source must be the original,
    including def bodies and theorem statements, up to EOL and final whitespace."""
    first=original.splitlines()[0]+"\n"
    i=generated.index(first)
    assert all(re.fullmatch(r"import [\w.]+",s) for s in generated[:i].splitlines())
    body=generated[i:]
    if mod in {"HardPhaseRecovery","TrailRetrace"}:
        inc="ShiftProof.inc" if mod=="HardPhaseRecovery" else "TrailLink.inc"
        addition=(BASE/inc).read_text().strip()+"\n\n"
        assert body.count(addition)==1
        body=body.replace(addition,"")
    check="  decide +kernel"
    total=0
    if mod=="TrailRetrace":
        firstproof="  exact RecoveryMask.Trail.input_replay.1"
        secondproof="  "+(BASE/"TrailPrefix.inc").read_text().strip()
        assert body.count(firstproof)==body.count(secondproof)==1
        body=body.replace(firstproof,check).replace(secondproof,check)
        total=2
    else:
        body,n=re.subn(r"^  exact RecoveryMask\.compact_sound RecoveryChecks\.\w+$",
                       check,body,flags=re.M)
        body,m=re.subn(r"^  (?:apply RecoveryMask\.(?:compact_sound|compactShift_sound|Trail\.to_prefix|splitRot RecoveryChecks\.\w+ RecoveryChecks\.\w+)|rw \[RecoveryMask\.Trail\.input_replay\.2\])\n  decide \+kernel$",
                       check,body,flags=re.M)
        total=n+m
    assert total==REPLACED[mod],(mod,total)
    assert body.rstrip()==original.rstrip(),mod

def make_audit(sources):
    declarations=[]
    for n,src in sources:
        scopes=[]
        for line in src.splitlines():
            if line.startswith('namespace '):
                scopes.append(line[10:].strip())
            elif line.startswith('end '):
                assert scopes.pop()==line[4:].strip(),n
            else:
                m=re.match(r'^(?:@\[simp\] )?theorem\s+([^\s:{(]+)',line)
                if m:declarations.append('.'.join(scopes+[m[1]]))
        assert not scopes,n
    assert len(declarations)==len(set(declarations))==497
    return 'import Phase49Blank\n\n'+''.join('#print axioms '+name+'\n' for name in declarations)

def verify_report(audit,log):
    expected=re.findall(r"^#print axioms (.+)$",audit,re.M)
    lines=re.sub(r"\s+"," ",log).strip()
    pattern=r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])"
    records=re.findall(pattern,lines)
    assert not re.sub(pattern,"",lines).strip(), "Unexpected diagnostics"
    assert [x for x,_ in records]==expected and len(expected)==497
    for x,ax in records:
        if ax:assert set(ax.split(", "))<={"propext","Classical.choice","Quot.sound"},(x,ax)

def plan(src,work):
    target=work/'overlay'
    target.mkdir()
    orig=pinned("ORIGINALS.sha256")
    gen=pinned("GENERATED.sha256")
    allsrc=pinned("SOURCES.sha256")
    assert (len(orig),len(gen),len(allsrc))==(51,49,94)
    assert set(orig)|set(gen)==set(allsrc)
    assert set(orig)&set(gen)=={m+'.lean' for m in REPLACED}
    for name,h in orig.items():
        assert sha(src/name)==h,("Release hash mismatch (preserve EOL)",name)
    subprocess.run([sys.executable,str(BASE/"generate.py"),str(src),str(target)],check=True)
    assert {p.name for p in target.glob('*.lean')}==set(gen)
    for name,h in gen.items():
        assert sha(target/name)==h,name
    for n in REPLACED:
        verify_headers(n,(src/(n+".lean")).read_text(),(target/(n+".lean")).read_text())
    resolved={}
    seen=set()
    def visit(n):
        if n in seen:return
        name=n+".lean"
        seen.add(n)
        root=target if name in gen else src
        f=root/name
        assert sha(f)==allsrc[name],name
        for row in f.read_text().splitlines():
            if row in {"import Std","import Lean.Elab.Tactic.Omega"}:continue
            if row.startswith("import "):
                m=re.fullmatch(r"import (\w+)",row)
                assert m and m[1]+".lean" in allsrc,row
                visit(m[1])
                assert m[1] in resolved
        resolved[n]=f
    visit("Phase49Blank")
    assert [n+".lean" for n in resolved]==list(allsrc)
    audit=make_audit([(n,f.read_text()) for n,f in resolved.items()])
    assert audit==(BASE/"AuditActivePhase.lean").read_text()
    report=(BASE/"axioms-active-phase.txt").read_text()
    verify_report(audit,report)
    print("Verified all sources, 24 modified proof bodies, and 497 expected axiom reports.")
    return resolved

def replay(work,resolved):
    out=work/"lib"
    out.mkdir()
    env=dict(os.environ,LEAN_PATH=str(out),LEAN_NUM_THREADS="1")
    base=["lean","-j1","-M4096","-DwarningAsError=true"]
    ver=subprocess.check_output(["lean","--version"],env=env,text=True)
    assert "version 4.36.0," in ver or "version 4.36.0 " in ver,ver
    for n,f in resolved.items():
        print("Checking",n,flush=True)
        subprocess.run([*base,"-R",str(f.parent),"-o",str(out/(n+".olean")),str(f)],
                       env=env,cwd=work,check=True)
    audit=BASE/"AuditActivePhase.lean"
    log=subprocess.check_output([*base,"-DElab.async=false",str(audit)],
                                cwd=work,env=env,text=True,stderr=subprocess.STDOUT)
    (work/"audit.log").write_text(log)
    verify_report(audit.read_text(),log)
    assert log==(BASE/"axioms-active-phase.txt").read_text()
    print("Replay passed. Use the following directory in LEAN_PATH:",out)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("release",type=Path,help="root of the pinned release checkout")
    choice=p.add_mutually_exclusive_group(required=True)
    choice.add_argument("--plan-only",action="store_true",help="validate generation, sources, headers and audit manifest only")
    choice.add_argument("--replay",type=Path,metavar="WORK",help="new private output directory outside the release checkout")
    args=p.parse_args()
    src=args.release.resolve()
    for name,h in pinned("SHA256SUMS").items():
        assert sha(BASE/name)==h,name
    if args.plan_only:
        with tempfile.TemporaryDirectory() as tmp:
            plan(src,Path(tmp))
        print("Plan only: Lean not invoked.")
    else:
        work=args.replay.resolve()
        assert not work.is_relative_to(src)
        work.mkdir()
        replay(work,plan(src,work))

if __name__=="__main__":
    main()
