"""Generate untrusted dual-credit triangle witnesses for EdgeCone.lean."""
import argparse
from collections import deque
from pathlib import Path

NS = "LangtonsAnt.Oblique.Flow.Roof"
CAPS = {2: 6, 3: 10, 4: 15, 5: 29}


def solve(d):
    # East, south, west, north. Both boundary tolls count the incoming
    # or outgoing edge at the origin; these alternatives are exclusive.
    ports = [(0, j, 0) if j % 2 == d % 2 else (j, 0, 3) for j in range(d+1)]
    dx, dy = (1, 0, -1, 0), (0, -1, 0, 1)
    bits = (d+1)*(d+2)//2
    west, south = bytearray(1 << bits), bytearray(1 << bits)
    west[0] = south[0] = 1
    active = bytearray(1 << bits)
    queue = deque([0])
    while queue:
        a = queue.popleft()
        active[a] = 0
        for x, y, r in ports:
            b, u, v = a, west[a], south[a]
            for _ in range(64):
                if x+y > d:
                    break
                if x < 0 or y < 0:
                    if west[b] < u or south[b] < v:
                        if max(u, v) > CAPS[d]+1:
                            raise ValueError(f"depth {d}: budget exceeded")
                        west[b] = max(west[b], u)
                        south[b] = max(south[b], v)
                        if not active[b]:
                            active[b] = 1
                            queue.append(b)
                    break
                bit = 1 << ((x+y)*(x+y+1)//2 + x)
                nxt = (r-1 if b & bit else r+1) % 4
                if x == y == 0:
                    u += r == 0 or nxt == 2
                    v += r == 3 or nxt == 1
                b ^= bit
                r = nxt
                x += dx[r]
                y += dy[r]
            else:
                raise ValueError(f"depth {d}: fuel exhausted")
    if max(west) != CAPS[d]+1 or max(south) != CAPS[d]+1:
        raise ValueError(f"depth {d}: unexpected maxima")
    return bits, west, south


def emit(out, name, deps, body):
    with (out / (name + ".lean")).open("x") as f:
        for dep in deps:
            print(f"import {dep}", file=f)
        print(f"\nnamespace {NS}\nset_option maxRecDepth 4096\nset_option maxHeartbeats 0\n", file=f)
        print(body, file=f)
        print(f"\nend {NS}", file=f)


def data(out, d, bits, west, south):
    prefix = f"EdgeCredit{d}"
    width = min(1024, 1 << bits)
    lines = []
    for j, start in enumerate(range(0, 1 << bits, width)):
        x = 0
        for i in reversed(range(start, start+width)):
            x = (x << 10) + west[i] + south[i]*32
        lines.append(f"def slot{d}_{j} : Nat := {x:#x}")
    # Branches are closed functions. Avoid substituting the dynamic index
    # into all the leaves of a large selection tree on each reduction.
    def tree(lo, hi):
        if hi-lo == 1:
            return f"(fun _ => slot{d}_{lo})"
        mid = (lo+hi)//2
        term = f"(fork{d} {mid} {tree(lo,mid)} {tree(mid,hi)})"
        if hi-lo == 64:
            lines.append(f"def group{d}_{lo} : Nat → Nat := {term}")
            return f"group{d}_{lo}"
        return term
    lines.append(f"def fork{d} (m : Nat) (l r : Nat → Nat) (i : Nat) := bif Nat.blt i m then l i else r i")
    lines.extend([
        f"def bank{d} : Nat → Nat := {tree(0, (1 << bits)//width)}",
        f"def credit{d} (b : Nat) := if b < 2^{bits} then",
        f"  (bank{d} (b/{width}) >>> (10*(b%{width}))) &&& 1023 else 0",
        f"def test{d} := test {d} {CAPS[d]} 64 credit{d}",
    ])
    emit(out, prefix, ["EdgeCone"], "\n".join(lines))
    return prefix


def generate(out, d):
    bits, west, south = solve(d)
    name = data(out, d, bits, west, south)
    power, piece = min(bits, 12), min(bits, 7)
    deps, finals = [], []
    def label(k, a):
        return f"proof{d}_{k}_{a}"
    def merge(k, a):
        left, right = label(k-1, a), label(k-1, a+(1 << (k-1)))
        return f"theorem {label(k,a)} : block test{d} {k} {a} = true := merge {left} {right}"
    loads = []
    for j, start in enumerate(range(0, 1 << bits, 1 << power)):
        end = start + (1 << power)
        loads.append(sum(bool(x) for x in west[start:end]))
        parts = []
        for k in range(piece, power+1):
            for a in range(start, end, 1 << k):
                term = merge(k, a) if k > piece else (
                    f"theorem {label(k,a)} : block test{d} {k} {a} = true := by decide +kernel")
                parts.append(("" if k == power else "private ") + term)
        child = f"EdgeProof{d}_{j:04d}"
        deps.append(child)
        emit(out, child, [name], "\n".join(parts))
    for k in range(power+1, bits+1):
        for a in range(0, 1 << bits, 1 << k):
            finals.append(merge(k, a))
    finals.append(f"""
theorem safe{d} : Safe {d} {CAPS[d]} 64 credit{d} :=
  safe_of_block (k:={bits}) (by decide +kernel)
    (fun b hb => by simp [credit{d}, Nat.not_lt.mpr hb]) {label(bits,0)}
#print axioms safe{d}""")
    emit(out, f"EdgeSafe{d}", deps, "\n".join(finals))
    print(f"depth={d} reachable={sum(loads)} chunks={len(deps)} "
          f"peak={max(loads)} index={loads.index(max(loads))}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--only", type=int, nargs="+", choices=CAPS)
    args = parser.parse_args()
    args.out.mkdir()
    for level in args.only or CAPS:
        generate(args.out, level)
