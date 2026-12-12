"""Regenerate TripleTable.lean. The generated masks are checked in the kernel."""
from pathlib import Path


def masks(mirror):
    z = 3 if mirror else 0
    start = 2**240-1 if mirror else 0
    stack, seen = [start], {start}
    while stack:
        b = stack.pop()
        for y in range(2, 9, 2):
            x, d, q = 0, 0, b
            for _ in range(200):
                if not z <= 3*y-2*x <= z+24:
                    break
                if x < 0:
                    if q not in seen:
                        stack.append(q)
                        seen.add(q)
                    break
                assert x < 9 and 0 <= y < 16
                bit = 1 << (16*x + y)
                d = (d + (-1 if q & bit else 1)) % 4
                q ^= bit
                x += (1, 0, -1, 0)[d]
                y += (1, -1, -1, 1)[d]
            else:
                raise ValueError("exhausted fuel")
    assert len(seen) == (4425 if mirror else 6012)
    return sorted(seen)


def node(xs):
    if len(xs) <= 8:
        return ".leaf [" + ", ".join(map(hex, xs)) + "]"
    k = len(xs) // 2
    return f".fork {xs[k]:#x} (\n  {node(xs[:k])}) (\n  {node(xs[k:])})"



def write(out, mod, deps, body):
    with (out/(mod+".lean")).open("x") as f:
        for dep in deps:
            f.write("import " + dep + "\n")
        f.write("""
namespace LangtonsAnt.Oblique.Triple
open WhiteBarrier
set_option maxRecDepth 10000
set_option maxHeartbeats 0

"""+body.rstrip()+"\n\nend LangtonsAnt.Oblique.Triple\n")


def table(out, mirror):
    key = "Black" if mirror else "White"
    tree = "south" if mirror else "east"
    o = "true" if mirror else "false"
    defs, proofs, deps, checked = [], [], [], []
    module = "Triple" + key + "Data"

    def group(xs, name, ds, ps):
        if len(xs) <= 18:
            body = "\n  " + node(xs)
            proof = "by decide +kernel"
        else:
            k = len(xs) // 2
            group(xs[:k], name+"L",ds,ps)
            group(xs[k:], name+"R",ds,ps)
            body = f" .fork {xs[k]:#x} {name}L {name}R"
            proof = f"MaskTree.all_fork {xs[k]:#x} ok_{name}L ok_{name}R"
        ds.append(f"def {name} : MaskTree :={body}\n")
        ps.append(f"theorem ok_{name} : {name}.all (valid {o} {tree}) = true :=\n  {proof}\n")

    def top(xs, name):
        if len(xs) <= 220:
            ds, ps = [], []
            group(xs, name, ds, ps)
            part = f"Triple{key}Part{len(deps):03d}"
            chunk = f"Triple{key}Chunk{len(checked):03d}"
            write(out,part,["TripleMachine"],"".join(ds))
            write(out,chunk,[module],"".join(ps))
            deps.append(part)
            checked.append(chunk)
            return
        k = len(xs) // 2
        top(xs[:k],name+"L")
        top(xs[k:],name+"R")
        defs.append(f"def {name} : MaskTree := .fork {xs[k]:#x} {name}L {name}R\n")
        proofs.append(f"theorem ok_{name} : {name}.all (valid {o} {tree}) = true :=\n"
                      f"  MaskTree.all_fork {xs[k]:#x} ok_{name}L ok_{name}R\n")
    top(masks(mirror), tree)
    write(out,module,deps,"".join(defs))
    final = f"Triple{key}Final"
    write(out,final,checked,"".join(proofs))
    return final


def main():
    import sys
    out=Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    write(out,"TripleTable",[table(out,False),table(out,True)],"""
theorem certified (o : Bool) : ∃ good, Safe o good := by
  cases o with
  | false => exact ⟨_,safe_of_tree (by decide +kernel) ok_east⟩
  | true => exact ⟨_,safe_of_tree (by decide +kernel) ok_south⟩

#print axioms certified
""")

if __name__ == "__main__":
    main()
