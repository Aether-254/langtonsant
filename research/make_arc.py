#!/usr/bin/env python3
"""Generate untrusted extended-replay candidates from the pinned search."""
import argparse
from hashlib import sha256
from pathlib import Path
import resource
import subprocess
import sys

CPP = "022bda4d8b6b57924afaaff49806cdb83265b9ac714f79f1a1374db2c0424fdf"
PY = "8bba015c3a74c148dba5b084edb12f63ff3dd74c62589b1b53fd31828e729ea8"
CASES = {
    "Arc": (8, "88d80d1ad07bda847f9463d2f47b41a33618375424a5da56464142df74e39d29"),
    "Cove": (2, "a8f178d25159c5bf2b9629e84aa9d1879a5b3be74429624d16d1db6c4152e555"),
    "Vent": (0, "a35d01e853983a10ca51c17378d5afe5eee6631b87d9be292a7eb67d45488fc6"),
}

# Upper wall: minimize the first protected high contact needed, allowing
# a previous, unprotected overrun. The tape starts at the first east column.
ARC = """
int bump(const Mask& m, int h, int price) {
    int x=0, d=0;
    array<uint32_t,MAXCOLS> b{};
    copy(m.begin(),m.end(),b.begin());
    for (int t=0; t<1400; ++t) {
        if (x<0 || x>=MAXCOLS) return price;
        if (h<0) return 1;
        if (h>WIDTH) price=min(price,x+2);
        if (h>23) return price;
        int c=(b[x]>>h)&1;
        b[x]^=1u<<h;
        d=(d+2*c+3)%4;
        x+=(d==0)-(d==2);
        h+=d<2 ? 1 : -1;
    }
    return price;
}
"""

# A lower overrun is accepted only when its continuation passes Lean's
# tighter test. No leading-column bits are needed for the retry.
COVE = """
bool retry(const Mask& m, int h, int q) {
    array<uint32_t,MAXCOLS+1> b{};
    for (int i=0; i<MAXCOLS; ++i) b[i+1]=m[i]<<8;
    int d=0, x=1;
    for (int t=0; t<1024; ++t) {
        if (x<0 || x>MAXCOLS) return false;
        if (h>WIDTH) return true;
        if (x==0 && h>=0) return false;
        if (h<0 && x<q-1) return true;
        if (h < -6) return false;
        int c=(b[x]>>(h+8))&1;
        b[x]^=1u<<(h+8);
        d=(d+2*c+3)%4;
        x+=(d==0)-(d==2);
        h+=d<2 ? 1 : -1;
    }
    return false;
}
"""


def pinned(path, expected):
    data = path.read_bytes()
    actual = sha256(data).hexdigest()
    if actual != expected:
        raise ValueError(f"{path}: expected {expected}, got {actual}")
    return data


def adapt(cpp, name, q):
    cpp = cpp.replace("return {1,t+1,mx,h};", "return {1,t+1,x,h};")
    cpp = cpp.replace("seen.size()>5000000", "seen.size()>19000000")
    cpp = cpp.replace("Search s(23,4,1,8);", "Search s(25,4,1,28);")
    cpp = cpp.replace("10,0,17);", f"10,0,{q});").replace("v<=17", f"v<={q}").replace("v>17", f"v>{q}")
    if name == "Arc":
        cpp = cpp.replace("const int BAD=", ARC + "const int BAD=")
        return cpp.replace("p.peak=x+2;", "p.peak=tag==1 && h>WIDTH ? bump(r.z,e,x+2) : 1;")
    cpp = cpp.replace("const int BAD=", COVE + "const int BAD=")
    cpp = cpp.replace("p.peak=x+2;", "p.peak=tag==1 && h<0 ? x+2 : 1;")
    cpp = cpp.replace("if(p.peak>b)return BAD;",
                      "if(p.peak>b)return retry(rows[id].z,lane*2,b)?b:BAD;")
    # The cut is either at its original location, or exactly one column later.
    cpp = cpp.replace("uint16_t gateIdx=0;", "uint16_t gateIdx=0; int phase=0;")
    cpp = cpp.replace("int intern(const Mask&m){",
                      "int intern(const Mask&m,int phase=0){"
                      "auto key=m; if(m.back())abort(); key.back()=phase;")
    cpp = cpp.replace("ids.emplace(m,", "ids.emplace(key,")
    cpp = cpp.replace("r.z=m;", "r.z=m;r.phase=phase;")
    cpp = cpp.replace("p.direct=intern(b);", "p.direct=intern(b,r.phase);")
    cpp = cpp.replace("PairOpt{intern(c),", "PairOpt{intern(c,1),")
    cpp = cpp.replace("if(h<0||h>WIDTH)return 1;",
                      "if(h>WIDTH)return rows[id].phase?1:solve(id,west(1,h-1),a,budget);"
                      "if(h<0)return 1;", 1)
    cpp = cpp.replace("if(h<0||h>WIDTH)return;",
                      "if(h>WIDTH){if(!rows[data[r].id].phase)add(r,west(1,h-1),a);return;}"
                      "if(h<0)return;", 1)
    cpp = cpp.replace("if(c.cost<=b)", "if(b+rows[id].phase!=2)abort();if(c.cost<=b)")
    cpp = cpp.replace("int v=branch(id,lane,a,b);", "int v=branch(id,lane,a,b);if(v<=b)v=b;")
    return cpp.replace("s.extract(v,3,out);", "s.extract(v,1,out);")


def proof_only(out):
    # These definitions are reduced by the kernel, never run as Lean code.
    # Omitting their executable IR leaves room to import the other certificates.
    for stem in ("VentTable", "VentValues", "VentLookup"):
        for p in out.glob(stem + "*.lean"):
            text = p.read_text(encoding="utf-8")
            p.write_text(text.replace("\ndef ", "\nnoncomputable def "), encoding="utf-8")


def generate(root, out, name):
    q, digest = CASES[name]
    work = out / name
    work.mkdir()
    source = work / "rows.cpp"
    cpp = pinned(root / "make_energy_rows.cpp", CPP).decode()
    if name == "Vent":
        prefix = cpp.split("const int BAD=", 1)[0]
        prefix = prefix.replace("return {1,t+1,mx,h};", "return {1,t+1,x,h};")
        (work / "vent_prefix.hpp").write_text(prefix, encoding="utf-8")
        source = Path(__file__).with_name("vent_rows.cpp")
    else:
        source.write_text(adapt(cpp, name, q), encoding="utf-8")
    exe, binary = work / "rows", work / "rows.bin"
    subprocess.run(["g++", "-std=c++17", "-O3", "-I", work, source, "-o", exe], check=True)
    subprocess.run([exe.resolve(), binary], check=True)
    pinned(binary, digest)
    py = pinned(root / "make_energy.py", PY).decode()
    py = py.replace("LangtonsAnt.Twelve.Energy.Certified",
                    f"LangtonsAnt.Twelve.Energy.{name}.Certified")
    py = py.replace("TwelveEnergy", name)
    py = py.replace("def checkRow := rowCheck", "def checkRow := review")
    py = py.replace("(rows 0).q = 17", f"(rows 0).q = {q}")
    if name in ("Cove", "Vent"):
        # A leading-column overhang can change parity. Retain the top
        # bit as well; the low bit remains constant within each lane.
        py = py.replace(" or a.bit_count()%2", "").replace("((a>>1)&2047)", "(a>>1)")
        decoder = "fullRow" if name == "Cove" else "Cove.fullRow"
        py = py.replace("def rows := decodeRow", f"def rows := {decoder}")
    script = work / "encode.py"
    script.write_text(py, encoding="utf-8")
    # Keep the dictionary and lookup blocks unchanged; shorten the individual
    # kernel reductions (notably rows 27136..27263) under -M1536.
    options = ["--dict-size", "8", "--group-size", "128", "--piece", "8"] if name == "Vent" else []
    subprocess.run([sys.executable, "-I", script, binary, out, *options], check=True)
    if name == "Vent":
        proof_only(out)
    print(f"{name}: {digest}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--only", nargs="+", choices=CASES)
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_STACK, (64 << 20, resource.getrlimit(resource.RLIMIT_STACK)[1]))
    args.output.mkdir(parents=True, exist_ok=False)
    for key in (args.only or CASES):
        generate(args.upstream, args.output, key)
