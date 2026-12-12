"""Generate exact-depth return masks. The kernel verifies every closure claim."""
from pathlib import Path


def masks(q, wide):
    lo, hi = (8, 41) if wide else (4, 39)
    ports = [z-(not q) for z in range(10, 41 if wide else 35, 6)]
    seen = {0}
    data = [0]
    for k in data:
        b, n = divmod(k, 16)
        assert n < 11
        for initial in ports:
            x, z, east, a = 0, initial, True, b
            for _ in range(180):
                first = 1 << (44*x + z)
                north = east == bool(a & first)
                a ^= first
                z += 3 if north else -3
                if not lo <= z <= hi:
                    break
                second = 1 << (44*x + z)
                east = north != bool(a & second)
                a ^= second
                z += 1 if q == east else -1
                if not lo <= z <= hi:
                    break
                x += 1 if east else -1
                if x < 0:
                    key = 16*a+n+1
                    if n < 10 and key not in seen:
                        data.append(key)
                        seen.add(key)
                    break
            else:
                raise ValueError("exhausted fuel")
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
namespace LangtonsAnt.Oblique.Eleven
open WhiteBarrier
set_option maxRecDepth 10000
set_option maxHeartbeats 0

"""+body.rstrip()+"\n\nend LangtonsAnt.Oblique.Eleven\n")


def table(out, q, wide):
    key = ("Plus" if q else "Minus") + ("Six" if wide else "Five")
    tree = key.lower()
    o = str(q).lower()+" "+str(wide).lower()
    defs, proofs, parts, checked, deps = [], [], [], [], []
    module = "Eleven" + key + "Data"

    def group(xs, name, ds, ps):
        if len(xs) <= 10:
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
        if len(xs) <= 190:
            ds, ps = [], []
            group(xs, name, ds, ps)
            chunk = f"Eleven{key}Chunk{len(checked):03d}"
            parts.append("".join(ds))
            write(out,chunk,[module],"".join(ps))
            checked.append(chunk)
            return
        k = len(xs) // 2
        top(xs[:k],name+"L")
        top(xs[k:],name+"R")
        defs.append(f"def {name} : MaskTree := .fork {xs[k]:#x} {name}L {name}R\n")
        proofs.append(f"theorem ok_{name} : {name}.all (valid {o} {tree}) = true :=\n"
                      f"  MaskTree.all_fork {xs[k]:#x} ok_{name}L ok_{name}R\n")
    xs = masks(q, wide)
    print(key, len(xs))
    top(xs, tree)
    for i in range(0,len(parts),16):
        part = f"Eleven{key}Part{len(deps):03d}"
        write(out,part,["ElevenMachine"],"".join(parts[i:i+16]))
        deps.append(part)
    write(out,module,deps,"".join(defs))
    final = f"Eleven{key}Final"
    write(out,final,checked,"".join(proofs)+f"\ntheorem safe_{tree} : ∃ good, Safe {o} good :=\n  ⟨_,safe_of_tree (by decide +kernel) ok_{tree}⟩\n")
    return final


def main():
    import sys
    out=Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    mods = [table(out,q,w) for q in (True, False) for w in (True, False)]
    write(out, "ElevenTables", mods, """
theorem certified (q wide : Bool) : ∃ good, Safe q wide good := by
  cases q <;> cases wide
  · exact safe_minusfive
  · exact safe_minussix
  · exact safe_plusfive
  · exact safe_plussix

#print axioms certified
""")


if __name__ == "__main__":
    main()

