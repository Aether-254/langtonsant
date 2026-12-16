"""Emit a bit-parallel packet witness, not a trusted search result."""
import argparse
from pathlib import Path

K = 15
HIGH = 28 - K
PACKETS = 1 << HIGH
GROUP = 64
PIECE = 4
NAME = f"Hex{K}"
NS = f"LangtonsAnt.Oblique.Flow.Sextant.T{K}"


def emit(out, stem, imports, lines):
    header = "\n".join("import " + x for x in imports)
    text = (header + f"\n\nnamespace {NS}\nset_option maxRecDepth 4096\n"
            "set_option maxHeartbeats 0\n" + "\n".join(lines) + f"\nend {NS}\n")
    with (out / (stem + ".lean")).open("x", encoding="utf-8") as f:
        f.write(text)
    return stem


def packed(buf):
    if len(buf) != 1 << K or max(buf) > 53:
        raise ValueError("invalid credit packet")
    if not buf.strip(b"\0"):
        return 0
    xs = bytearray()
    for a, b, c, d in zip(buf[::4], buf[1::4], buf[2::4], buf[3::4]):
        xs.extend((a+64*(b % 4), b//4+16*(c % 16), c//16+4*d))
    return int.from_bytes(xs, "little")


def tree(a, b, step, leaf):
    if b-a == step:
        return leaf(a)
    m = (a+b)//2
    left, right = tree(a, m, step, leaf), tree(m, b, step, leaf)
    return left if left == right else f"(fork {m} {left} {right})"


def data(out, path):
    base = emit(out, NAME+"Base", ["SextantCheck"], [
        "noncomputable def fork (m : Nat) (l r : Bank) (i : Nat) := bif Nat.blt i m then l i else r i"])
    deps, active = [], set()
    with path.open("rb") as f:
        def leaf(q):
            word = packed(f.read(1 << K))
            if not word:
                return "(fun _ => 0)"
            active.add(q)
            lines.append(f"noncomputable def credit{q} : Nat := {word:#x}")
            return f"(fun _ => credit{q})"
        for i in range(0, PACKETS, GROUP):
            lines = []
            lookup = tree(i, i+GROUP, 1, leaf)
            lines.append(f"noncomputable def part{i} : Bank := {lookup}")
            deps.append(emit(out, NAME+f"Data{i:05d}", [base], lines))
        if f.read(1):
            raise ValueError("trailing credits")
    lookup = tree(0, PACKETS, GROUP, lambda i: f"part{i}")
    module = emit(out, NAME+"Lookup", deps, [
        f"noncomputable def bank : Bank := {lookup}",
        f"noncomputable def tab (q : Nat) := if q < 2^{HIGH} then bank q else 0",
        f"noncomputable def good := test {K} tab"])
    return module, active


def label(depth, start):
    return f"region_{depth}_{start}"


def branch(lines, active, depth, start, root):
    key = label(depth, start)
    head = ("" if root else "private ") + (
        f"theorem {key} : Roof.block good {depth} {start} = true :=")
    stop = start + (1 << depth)
    if not any(i in active for i in range(start, stop)):
        lines.append(f"{head} by decide +kernel")
    elif depth == 0:
        args = []
        for port in range(7):
            name = f"port_{start}_{port}"
            args.append(name)
            lines.append(f"private theorem {name} : launch {K} tab {start} {port} = true :="
                         " by decide +kernel")
        lines.append(f"{head}\n  join_ports (k:={K}) (q:={start}) (T:=tab) "
                     "(by decide +kernel) " + " ".join(args))
    else:
        left = branch(lines, active, depth-1, start, False)
        right = branch(lines, active, depth-1, (start+stop)//2, False)
        lines.append(f"{head} Roof.merge {left} {right}")
    return key


def generate(out, path):
    out.mkdir()
    lookup, active = data(out, path)
    deps = []
    for i in range(0, PACKETS, 1 << PIECE):
        lines = []
        branch(lines, active, PIECE, i, True)
        deps.append(emit(out, NAME+f"Proof{i >> PIECE:04d}",
                         [lookup, "SextantPackets"], lines))
    lines = []
    for d in range(PIECE+1, HIGH+1):
        for i in range(0, PACKETS, 1 << d):
            left = label(d-1, i)
            right = label(d-1, i+(1 << (d-1)))
            lines.append(f"theorem {label(d,i)} : Roof.block good {d} {i} = true :="
                         f" Roof.merge {left} {right}")
    lines.append(f"""
theorem sealedTable : Closed {K} tab :=
  closed_of_block (n:={HIGH}) (by decide +kernel)
    (fun q hq => by simp [tab,Nat.not_lt.mpr hq]) {label(HIGH,0)}

#print axioms sealedTable""")
    emit(out, NAME+"Final", deps, lines)
    print(f"{NAME} active={len(active)}/{PACKETS} pieces={len(deps)}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("credits", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    generate(args.output, args.credits)
