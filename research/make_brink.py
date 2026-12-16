#!/usr/bin/env python3
"""Generate the one-sided energy rosters from 1095eba, inside the sandbox.

The original energy-window search and encoder are inputs, never edited
in place. The two Brink searches change the cost of a right replay and
solver capacity. The optional Ledge search also delays the phase gates.
BrinkCheck and LedgeCheck recheck the decoded data independently.
"""
import argparse
from pathlib import Path
from hashlib import sha256
import resource
import subprocess
import sys

CPP = "022bda4d8b6b57924afaaff49806cdb83265b9ac714f79f1a1374db2c0424fdf"
PY = "8bba015c3a74c148dba5b084edb12f63ff3dd74c62589b1b53fd31828e729ea8"
CASES = {
    "Lower": (3, "cb694a5c8b268a1035e5fc786b0688d75d938210e87e2cb3050f2435713a39c5"),
    "Upper": (11, "76f2c778d991d90eac7e316a27c26124efde27838ca0ac782ddeaf630482fc82"),
}
LEDGE = (12, "806faf9009b056573601b9204ff397f972c53108b6aeb18c882de3748ca4f42f")


def verified(path, expected):
    data = path.read_bytes()
    actual = sha256(data).hexdigest()
    if actual != expected:
        raise ValueError(f"{path}: expected {expected}, got {actual}")
    return data


def delayed(cpp):
    # The phase is part of the memoization key; keep it out of the tape.
    cpp = cpp.replace("uint16_t gateIdx=0;", "uint16_t gateIdx=0; int phase=0;")
    cpp = cpp.replace("int intern(const Mask&m){",
                      "int intern(const Mask&m,int phase=0){"
                      "auto key=m; if(m.back())abort(); key.back()=phase;")
    cpp = cpp.replace("ids.emplace(m,", "ids.emplace(key,")
    cpp = cpp.replace("r.z=m;", "r.z=m;r.phase=phase;")
    cpp = cpp.replace("allowed(r.z)>>e", "(r.phase<1?65535:allowed(r.z))>>e")
    cpp = cpp.replace("p.direct=intern(b);", "p.direct=intern(b,r.phase);")
    cpp = cpp.replace("PairOpt{intern(c),", "PairOpt{intern(c,min(2,r.phase+j+1)),")
    cpp = cpp.replace("int g=western[", "int g=rows[id].phase<2?65535:western[")
    return cpp.replace("put16(v.q);put16(0);", "put16(v.q);put16(rows[v.id].phase);")


def generate(upstream, out, name):
    ledge = name == "Ledge"
    q, digest = LEDGE if ledge else CASES[name]
    upper = name != "Lower"
    prefix = "Ledge" if ledge else "Brink" + name
    path = out / prefix
    path.mkdir(parents=True, exist_ok=False)
    cpp = verified(upstream / "make_energy_rows.cpp", CPP).decode()
    py = verified(upstream / "make_energy.py", PY).decode()

    # The original max x inside a replay is not the charge. Preserve the
    # exact hit column instead, including on an intermediate vertical step.
    condition = "h>WIDTH" if upper else "h<0"
    cpp = cpp.replace("return {1,t+1,mx,h};", "return {1,t+1,x,h};")
    cpp = cpp.replace("p.peak=x+2;", f"p.peak=(tag==1 && {condition} ? x+2 : 1);")
    cpp = cpp.replace("seen.size()>5000000", "seen.size()>19000000")
    cpp = cpp.replace("Search s(23,4,1,8);", "Search s(25,4,1,28);")
    cpp = cpp.replace("10,0,17);", f"10,0,{q});").replace("v<=17", f"v<={q}").replace("v>17", f"v>{q}")
    if ledge:
        cpp = delayed(cpp)
    source, exe, binary = path / "rows.cpp", path / "rows", path / "rows.bin"
    source.write_text(cpp, encoding="utf-8")
    subprocess.run(["g++", "-std=c++17", "-O3", source, "-o", exe], check=True)
    subprocess.run([exe.resolve(), binary], check=True)
    verified(binary, digest)

    # Keep the same dictionary and tree encoding. Every leaf invokes
    # our one-sided checker, and the initial distance is checked again.
    scope = "Ledge.Certified" if ledge else f"Brink.{name}"
    py = py.replace("LangtonsAnt.Twelve.Energy.Certified", f"LangtonsAnt.Twelve.Energy.{scope}")
    py = py.replace("TwelveEnergyCheck", "LedgeCheck" if ledge else "BrinkCheck")
    py = py.replace("TwelveEnergy", prefix)
    check = "review" if ledge else f"review {str(upper).lower()}"
    py = py.replace("def checkRow := rowCheck", f"def checkRow := {check}")
    py = py.replace("(rows 0).q = 17", f"(rows 0).q = {q}")
    script = path / "encode.py"
    script.write_text(py, encoding="utf-8")
    subprocess.run([sys.executable, "-I", script, binary, out], check=True)
    print(f"{prefix}: {digest}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="the energy-window directory at 1095eba")
    parser.add_argument("output", type=Path)
    parser.add_argument("--ledge", action="store_true", help="only the delayed upper gate")
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_STACK, (64 << 20, resource.getrlimit(resource.RLIMIT_STACK)[1]))
    args.output.mkdir(parents=True, exist_ok=False)
    for key in (("Ledge",) if args.ledge else CASES):
        generate(args.upstream, args.output, key)
