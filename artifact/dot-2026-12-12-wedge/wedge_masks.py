"""Generate candidate lower-triangle masks, fully replayed by Lean."""
from pathlib import Path
import sys


def masks():
    seen, todo = {0}, [0]
    for b in todo:
        for p in (2, 4, 6, 8):
            a, x, h, d = b, p, p, 2
            for _ in range(80):
                if x > 9:
                    break
                if h == 0:
                    assert x < 5
                    break
                if h > x:
                    if a not in seen:
                        seen.add(a)
                        todo.append(a)
                    break
                bit = 1 << (10*x + h)
                d = (d + (3 if a & bit else 1)) % 4
                a ^= bit
                if d % 2:
                    x += 2-d
                h += 1 if d < 2 else -1
            else:
                raise ValueError("exhausted scan")
    return sorted(seen)


def write(out, name, deps, body):
    with (out/(name+".lean")).open("x") as f:
        for dep in deps:
            f.write("import "+dep+"\n")
        f.write("""
namespace LangtonsAnt.Oblique.Wedge.Corner
open WhiteBarrier
set_option maxRecDepth 10000
set_option maxHeartbeats 0

"""+body.rstrip()+"\n\nend LangtonsAnt.Oblique.Wedge.Corner\n")


def main():
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    defs, checks, chunks = [], [], []

    def group(xs, name, ps):
        if len(xs) <= 10:
            body = ".leaf [" + ", ".join(map(hex, xs)) + "]"
            proof = "by decide +kernel"
        else:
            k = len(xs) // 2
            chunk = ps is checks and len(xs) <= 180
            inner = [] if chunk else ps
            group(xs[:k], name+"L", inner)
            group(xs[k:], name+"R", inner)
            body = f".fork {xs[k]:#x} {name}L {name}R"
            proof = f"MaskTree.all_fork {xs[k]:#x} ok_{name}L ok_{name}R"
            if chunk:
                ps = inner
        defs.append(f"def {name} : MaskTree := {body}\n")
        ps.append(f"theorem ok_{name} : {name}.all (checks (fun b => tree.has b)) = true :=\n  {proof}\n")
        if len(xs) > 10 and chunk:
            mod = f"WedgePart{len(chunks):03d}"
            write(out, mod, ["WedgeData"], "".join(ps))
            chunks.append(mod)

    xs = masks()
    group(xs, "tree", checks)
    write(out, "WedgeData", ["WedgeMachine"], "".join(defs))
    write(out, "WedgeFinal", chunks, "".join(checks)+"""
theorem certified : ∃ good, Safe good :=
  ⟨_,via_tree (by decide +kernel) ok_tree⟩

#print axioms certified
""")
    print("masks:", len(xs), "chunks:", len(chunks))


if __name__ == "__main__":
    main()
