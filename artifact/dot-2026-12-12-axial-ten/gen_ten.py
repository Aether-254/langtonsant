#!/usr/bin/env python3
"""Emit a Lean witness table and +kernel checks for ten axial rows.

The compressed roster is just a collection of proposals. All semantic
checks are performed inside Lean; the decoder is not in the trust base.
"""
from pathlib import Path
import base64
import hashlib
import lzma
import sys

NS = "LangtonsAnt.AxialTen.Generated"
HASH = "039cd975856cb66f99ff7f468ca849348535ca2673f7aafce53037e3b3311735"


def read():
    fn = Path(__file__).with_name("roster.xz.b64")
    txt = lzma.decompress(base64.b64decode(fn.read_bytes()))
    if hashlib.sha256(txt).hexdigest() != HASH:
        raise ValueError("roster digest mismatch")
    it = iter(txt.decode("ascii").splitlines())
    assert next(it) == "20 10570 2123"
    masks = [int(next(it), 16) for _ in range(2123)]
    rows = []
    for line in it:
        l, b, *v = line.split()
        z = [int(l), int(b, 16)] + [int(x) for x in v]
        rows.append(pack(z, [6, 50] + [12] * 6 + [14, 7] * 5))
    assert len(rows) == 10570
    return masks, rows


def pack(xs, widths):
    assert len(xs) == len(widths)
    n = 0
    for x, w in reversed(list(zip(xs, widths))):
        assert 0 <= x < 1 << w
        n = (n << w) | x
    return n


def groups(xs, stride, width):
    for i in range(0, len(xs), stride):
        vals = xs[i:i + stride]
        yield pack(vals, [width] * len(vals))


def tree(xs, make, a=0):
    if len(xs) == 1:
        return xs[0]
    k = len(xs) // 2
    return make(a+k, tree(xs[:k], make, a), tree(xs[k:], make, a+k))


def join(xs):
    return tree(xs, lambda _, l, r: f"Span.join ({l}) ({r})")


def write(out, name, imports, content):
    lines = [f"import {i}" for i in imports]
    lines += ["", f"namespace {NS}", "open AxialNine (Span)",
              "set_option maxRecDepth 50000", "set_option maxHeartbeats 0",
              "set_option Elab.async false", ""]
    lines += content + ["", f"end {NS}"]
    (out / (name + ".lean")).write_text("\n".join(lines)+"\n", encoding="utf-8")


def emit(out):
    out.mkdir(exist_ok=True, parents=True)
    masks, rows = read()
    mp = list(groups(masks, 16, 1024))
    rp = list(groups(rows, 64, 256))
    payload = mp + rp
    data = []
    ids = [f"packet{i:03}" for i in range(len(payload))]
    for off in range(0, len(payload), 48):
        name = f"TenData{off//48:02}"
        content = [f"def {ids[i]} : Nat := 0x{payload[i]:x}"
                   for i in range(off, min(len(payload), off+48))]
        write(out, name, ["TenCheck"], content)
        data.append(name)

    def route(xs):
        return tree(xs, lambda k, l, r: f"if g < {k} then ({l}) else ({r})")

    content = [f"def maskGroup (g : Nat) : Nat := {route(ids[:len(mp)])}",
               f"def rowGroup (g : Nat) : Nat := {route(ids[len(mp):])}",
               """
def mask (i : Nat) : Nat :=
  (maskGroup (i / 16) >>> (1024*(i%16))) % 2^1024

def row (i : Nat) : Row :=
  let v := rowGroup (i / 64) >>> (256*(i%64))
  ⟨v % 64, (v >>> 6) % 2^50,
    mask ((v >>> 56) % 4096),
    fun y => mask ((v >>> (68+12*(y/2))) % 4096),
    fun m => (v >>> (128+21*(m/2))) % 16384,
    fun m => (v >>> (142+21*(m/2))) % 128⟩

def roster : Table := ⟨20, 10570, row⟩
"""]
    write(out, "TenRoster", data, content)
    data.append("TenRoster")

    checks, names = [], []
    chunk, piece = 256, 32
    for off in range(0, len(rows), chunk):
        name = f"TenPiece{off//chunk:03}"
        hi = min(off+chunk, len(rows))
        pieces, content = [], []
        for start in range(off, hi, piece):
            k = min(piece, hi-start)
            item = f"part{start:05}"
            content += [f"private theorem {item} : Span roster.valid {start} {start+k} :=",
                        f"  Span.of_scan (a:={start}) (k:={k}) (by decide +kernel)"]
            pieces.append(item)
        final = f"block{off//chunk:03}"
        content += [f"theorem {final} : Span roster.valid {off} {hi} :=",
                    f"  {join(pieces)}"]
        write(out, name, ["TenRoster"], content)
        checks.append(name)
        names.append(final)
    content = ["theorem allRows : Span roster.valid 0 roster.count :=",
               f"  {join(names)}",
               "theorem certified : roster.Checked :=",
               "  ⟨by decide +kernel, allRows⟩",
               "#print axioms allRows", "#print axioms certified"]
    write(out, "TenComplete", checks, content)
    (out / "modules").write_text("\n".join(data + checks + ["TenComplete"])+"\n")


if __name__ == "__main__":
    emit(Path(sys.argv[1]))

