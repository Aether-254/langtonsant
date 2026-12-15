#!/usr/bin/env python3
"""Optional interpreter preflight; this is NOT a proof of any hypothesis."""
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

SOURCE = 'import TwinSearch\n\nopen LangtonsAnt.RankPorts\nopen LangtonsAnt.RankPorts.Packed\nopen LangtonsAnt.RankPorts.TwinWall\nset_option maxRecDepth 4096\ndef strNat (l : List Nat) : String := String.intercalate "," (l.map toString)\ndef costs (q : Probe) (is : List Nat) : Nat → Cursor → IO Unit\n| 0, _ => throw <| IO.userError s!"unexpected survivor at {strNat is}"\n| n+1, c => do\n  let opts := q.spec.options c\n  let mut sz := []\n  for (z,i) in opts.zipIdx do\n    sz := (z.1.length + z.2.length) :: sz\n    match q.spec.jump c z with\n    | some child => costs q (is ++ [i]) n child\n    | none => pure ()\n  IO.println s!"T {strNat is};{strNat sz.reverse}"\n\nprivate def deeper : Probe := ⟨false,9,39⟩\ndef main : IO Unit := do\n  costs deeper [0] deeper.depth start\n'
with tempfile.TemporaryDirectory() as work:
    f=Path(work)/"Explore.lean"
    f.write_text(SOURCE, encoding="utf-8")
    out=subprocess.check_output(["lean", "-j1", "-M1470", "-DwarningAsError=true", "--run", str(f)])
digest=sha256(out).hexdigest()
lines=out.decode("utf-8").splitlines()
assert all(x.startswith("T ") for x in lines)
n=sum(sum(bool(y) for y in x.split(";")[1].split(",")) for x in lines)
print(f"{len(lines)} prefixes, {n} matrix checks. Trace SHA-256: {digest}")
assert len(lines)==3249 and n==5703
assert digest=="4ed6c0574ae3b09769b71e4f45f93d29a3cbcba102ff8c87d8267ed8439ee957"
print("Interpreter only; deeper.work.good still requires a kernel proof.")
