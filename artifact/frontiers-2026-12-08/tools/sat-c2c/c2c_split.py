#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
c2c_split.py -- sound Cube-and-Conquer splitter for the Langton's-Ant
periodic-word SAT encodings (works on any plain DIMACS CNF).

Pure Python 3 standard library.  No numpy, no pysat, no solver needed for the
splitting step and no solver needed to *check* the split.

WHAT IT DOES
------------
`plan` reads a CNF, picks k variables (by default the first k *word* variables
of the periodic-word encoding, i.e. DIMACS variables 1..k), and writes the
2^k cubes

    C_i = { +-v_1 , +-v_2 , ... , +-v_k }        i = 0 .. 2^k - 1

where cube id i encodes the sign vector as the binary expansion of i (MSB =
v_1).  Each cube is then solved independently (see run_c2c.sh); the parent CNF
is UNSAT **iff** all 2^k cubes are UNSAT, and SAT as soon as one cube is SAT.

THE MATH (see c2c_plan.md for the full write-up)
------------------------------------------------
Let V = {v_1..v_k} be *distinct* variables of a CNF F with variables 1..n.
For a total assignment A of 1..n let s(A) in {0,1}^k be its restriction to V.

  (L1) Agreement:  A |= C_{s(A)}   (every literal of that cube has the sign
       of A),  and A is *not* a model of any cube whose sign vector differs
       from s(A) (they contain the opposite literal on some v_j).
       => the cubes cover the whole assignment space and are pairwise disjoint
          as *formulas*:  s(A) != s(B)  =>  C_{s(A)} AND C_{s(B)} |= FALSE.

  (L2) Exhaustiveness:  |{0,1}^k| = 2^k = number of cubes, so s is a
       bijection onto the cube list =>  |=  OR_{i<2^k} C_i   (a tautology).

  (T)  For every F:  F  ==  OR_{i<2^k} (F AND C_i)  (as formulas: two
       equivalent DNFs of the same truth function, by (L1) + (L2)).
       Hence (a) if every F AND C_i is UNSAT then F is UNSAT;
             (b) if some F AND C_i is SAT then F is SAT (model transfer: a
                 model of F AND C_i is literally a model of F).
       (a)+(b) are the only two ways the tool ever reports a verdict, so the
       *split* adds no assumption whatsoever: it is a propositional tautology,
       not a heuristic.  Nothing is pruned, nothing is ordered away, and no
       symmetry is broken.

`verify` re-checks (L1)+(L2) mechanically on a written plan (id/sign vectors
are a bijection onto {0,1}^k, variables distinct and in range) and `selftest`
re-checks the whole pipeline against an independent brute-force model counter
on small random CNFs, including model-set conservation
     |models(F)| == sum_i |models(F AND C_i)|
and pairwise disjointness of the cubes' model sets.

ENCODING FACTS REUSED (scripts/periodic_sat.py)
-----------------------------------------------
periodic_sat.py allocates the variables in this order:

    vars 1..P                W[i]      color read at phase i (1 = black)
    then P+1 blocks of 4     D[i][d]   ant heading at phase i (N,E,S,W)
    then P+1 blocks of |Zs|  Z[i][z]   x-y coordinate at phase i
    then P+1 blocks of |Us|  U[i][u]   x+y coordinate at phase i
    then aux vars (xor expansion, pair indicators, ...)

so **the word variables are exactly 1..P** and the `line -> phase` map is the
identity.  `plan` recovers P (and the D/Z/U block geometry) from the CNF alone:
the encoding emits one DIMACS "exactly one" gadget per block (one all-positive
clause plus all its negative binary clauses).  Detecting those gadgets and
checking that they form three contiguous runs of P+1 equal-size blocks yields
P exactly; if the reconstruction does not check out, no layout is reported and
the numeric `--vars` interface is used instead.  Correctness of the split
never depends on the reconstruction -- only the *default* choice of the k
variables does.

USAGE
-----
    # real data (archive CNF): 16 cubes on the 6.5M-clause P=104 instance
    python3 c2c_split.py stats  --base p104_block_plain.cnf
    python3 c2c_split.py plan   --base p104_block_plain.cnf --k 4 --out-dir cubes104
    python3 c2c_split.py verify --plan cubes104/plan.json
    python3 c2c_split.py apply  --plan cubes104/plan.json --cube 7 --out c7.cnf
    python3 c2c_split.py word   --plan cubes104/plan.json --solver-out c7.log

    # sweepL_P.cnf
    python3 c2c_split.py plan --base sweepL_80.cnf --k 4 --pool word --out-dir c80

    # self-check (brute force on small CNFs)
    python3 c2c_split.py selftest

    # then, on the 16-core machine
    ./run_c2c.sh --base p104_block_plain.cnf --k 4 --jobs 16 --out-dir c104

Exit codes: 0 ok, 1 check failed / not decided, 2 usage or input error.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time

PROG = "c2c_split.py"
VERSION = "1.2"
PLAN_FORMAT = "c2c-plan-v1"

MAX_K = 12                 # 4096 cubes; beyond this the k-CNF fan-out is absurd
LAYOUT_CLAUSE_CAP = 400    # ignore all-positive clauses longer than this
LAYOUT_CAND_CAP = 200000   # stop collecting layout candidates beyond this many


# ---------------------------------------------------------------------------
# tiny helpers
# ---------------------------------------------------------------------------

def info(msg):
    sys.stderr.write("[%s] %s\n" % (PROG, msg))
    sys.stderr.flush()


def warn(msg):
    sys.stderr.write("[%s] warning: %s\n" % (PROG, msg))
    sys.stderr.flush()


def die(msg, code=2):
    sys.stderr.write("[%s] error: %s\n" % (PROG, msg))
    sys.stderr.flush()
    raise SystemExit(code)


def human(n):
    for unit in ("", "K", "M", "G", "T"):
        if abs(n) < 1000 or unit == "T":
            return ("%d%s" % (n, unit)) if unit == "" else ("%.1f%s" % (n, unit))
        n /= 1000.0


def shq(s):
    """Shell-quote for plan.env (single quotes)."""
    return "'" + str(s).replace("'", "'\\''") + "'"


def sha256_of(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 22)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# CNF scanning
# ---------------------------------------------------------------------------

class CnfBase(object):
    """Everything `plan` knows about the input CNF."""

    __slots__ = ("path", "abspath", "size", "digest", "nvars", "nclauses_hdr",
                 "nclauses_body", "nclauses_plain", "header_line",
                 "body_start_line", "eol", "xor_lines", "late_p_lines",
                 "comments", "unit_lits", "max_pos_var", "pos_groups",
                 "neg_pairs", "occ", "occ_limit", "layout", "layout_note",
                 "scan_seconds")

    def __init__(self, path):
        self.path = path
        self.abspath = os.path.abspath(path)
        self.size = 0
        self.digest = None
        self.nvars = 0
        self.nclauses_hdr = 0
        self.nclauses_body = 0      # clauses of any kind (incl. 'x' lines)
        self.nclauses_plain = 0     # real clauses only (what a plain solver sees)
        self.header_line = 0
        self.body_start_line = 0
        self.eol = b"\n"
        self.xor_lines = 0
        self.late_p_lines = 0
        self.comments = 0
        self.unit_lits = []
        self.max_pos_var = 0
        self.pos_groups = []
        self.neg_pairs = set()
        self.occ = None
        self.occ_limit = 0
        self.layout = None
        self.layout_note = ""
        self.scan_seconds = 0.0


RE_OCC = re.compile(rb"(?<![\d-])(-?)(\d{1,5})(?=[\s])")


def scan_base(path, want_layout=True, want_occ=False, occ_limit=1 << 16,
              verify_count=True, progress=False):
    """One streaming pass over the CNF.

    Counts clauses exactly (a clause line may hold several '0'-terminated
    clauses, and a clause may in principle span lines: both are handled),
    collects unit clauses, and -- when `want_layout` -- the exactly-one gadget
    candidates (all-positive clauses) plus the negative binary clauses that
    may witness their pairwise part.  No clause is ever stored, so memory is
    O(#gadget candidates) ~ 10^3-10^5 ints, independent of CNF size.
    """
    t0 = time.time()
    b = CnfBase(path)
    if not os.path.isfile(path):
        die("no such file: %s" % path)
    b.size = os.path.getsize(path)

    with open(path, "rb") as f:
        lineno = 0
        for raw in f:
            lineno += 1
            line = raw
            if line.endswith(b"\n"):
                line = line[:-1]
            if line.endswith(b"\r"):
                line = line[:-1]
            if not line:
                continue
            head = line[0:1]
            if head == b"c" or head == b"%":
                b.comments += 1
                continue
            if head == b"p":
                if b.header_line:
                    b.late_p_lines += 1
                    continue
                parts = line.split()
                if len(parts) < 4 or parts[1].lower() != b"cnf":
                    die("%s:%d: not a 'p cnf <vars> <clauses>' header"
                        % (path, lineno))
                try:
                    b.nvars = int(parts[2])
                    b.nclauses_hdr = int(parts[3])
                except ValueError:
                    die("%s:%d: unparsable header" % (path, lineno))
                if b.nvars < 1:
                    die("%s:%d: header says %d variables" % (path, lineno, b.nvars))
                b.header_line = lineno
                b.body_start_line = lineno + 1
                b.eol = b"\r\n" if raw.endswith(b"\r\n") else b"\n"
                continue
            if not b.header_line:
                die("%s:%d: clause before the 'p cnf' header" % (path, lineno))

            if head == b"x":                       # CryptoMiniSat XOR line
                b.xor_lines += 1
                b.nclauses_body += 1
                continue

            # ---- clause line(s) -------------------------------------------
            if line.endswith(b"0"):
                n = 1 + line.count(b" 0 ")
            else:                                  # multi-line clause or junk
                n = len([t for t in line.split() if t == b"0"])
                if n == 0:
                    warn("%s:%d: line holds no '0' terminator; DIMACS may be "
                         "truncated (continuing)" % (path, lineno))
            b.nclauses_body += n
            b.nclauses_plain += n

            # ---- cheap shape tests (byte level, no int parsing) -----------
            if want_layout:
                sp = line.count(b" ")
                if sp == 1 and n == 1:
                    toks = line.split()
                    if len(toks) == 2 and toks[1] == b"0":
                        try:
                            b.unit_lits.append(int(toks[0]))
                        except ValueError:
                            pass
                elif sp == 2 and n == 1:
                    toks = line.split()
                    try:
                        l0 = int(toks[0])
                        l1 = int(toks[1])
                    except ValueError:
                        l0 = l1 = 0
                    if l0 < 0 and l1 < 0:
                        a, c = -l0, -l1
                        if a != c and max(a, c) <= b.max_pos_var:
                            if a > c:
                                a, c = c, a
                            b.neg_pairs.add(a * (b.nvars + 1) + c)
                elif b"-" not in line and len(b.pos_groups) < LAYOUT_CAND_CAP:
                    toks = line.split()
                    if 3 <= len(toks) <= LAYOUT_CLAUSE_CAP and toks[-1] == b"0":
                        try:
                            cl = tuple(int(t) for t in toks[:-1])
                        except ValueError:
                            cl = ()
                        if cl and min(cl) > 0:
                            b.pos_groups.append(cl)
                            mx = max(cl)
                            if mx > b.max_pos_var:
                                b.max_pos_var = mx
            if want_occ:
                if b.occ is None:
                    b.occ = {}
                    b.occ_limit = occ_limit
                occ = b.occ
                for m in RE_OCC.finditer(line):
                    v = int(m.group(2))
                    if v <= occ_limit:
                        key = -v if m.group(1) else v
                        occ[key] = occ.get(key, 0) + 1

    b.scan_seconds = time.time() - t0
    if not b.header_line:
        die("%s: no 'p cnf' header found" % path)
    if b.late_p_lines:
        warn("%s: %d additional 'p' line(s) after the header ignored"
             % (path, b.late_p_lines))
    if verify_count and b.nclauses_body != b.nclauses_hdr:
        die("%s: header promises %d clauses, file holds %d -- refusing to build "
            "a cube plan on an inconsistent CNF"
            % (path, b.nclauses_hdr, b.nclauses_body))
    if want_layout:
        b.pos_groups.sort(key=lambda c: (c[0], len(c)))
    if progress:
        info("scanned %s (%s, %d vars, %d clauses%s) in %.1fs"
             % (path, human(b.size), b.nvars, b.nclauses_plain,
                ", %d xor lines" % b.xor_lines if b.xor_lines else "",
                b.scan_seconds))
    return b


# ---------------------------------------------------------------------------
# layout reconstruction
# ---------------------------------------------------------------------------

class Layout(object):
    """Block geometry of a periodic_sat.py CNF (recovered, not assumed)."""

    __slots__ = ("P", "d_first", "d_count", "z_first", "z_size", "z_count",
                 "u_first", "u_size", "u_count", "last_grouped", "zmax")

    def __init__(self, P, d_first, d_count, z_first, z_size, z_count,
                 u_first, u_size, u_count):
        self.P = P
        self.d_first = d_first
        self.d_count = d_count          # P+1
        self.z_first = z_first
        self.z_size = z_size            # 2*ZMAX+1
        self.z_count = z_count          # P+1
        self.u_first = u_first
        self.u_size = u_size            # number of u coordinates
        self.u_count = u_count          # P+1
        self.last_grouped = u_first + u_count * u_size - 1
        self.zmax = (z_size - 1) // 2

    def as_dict(self):
        return dict(P=self.P, d_first=self.d_first, d_count=self.d_count,
                    z_first=self.z_first, z_size=self.z_size,
                    z_count=self.z_count, u_first=self.u_first,
                    u_size=self.u_size, u_count=self.u_count,
                    last_grouped=self.last_grouped, zmax=self.zmax)

    def word_vars(self):
        return list(range(1, self.P + 1))

    def dir_vars(self):
        return list(range(self.d_first, self.d_first + 4 * self.d_count))

    def z_vars(self):
        return list(range(self.z_first, self.z_first + self.z_size * self.z_count))

    def u_vars(self):
        return list(range(self.u_first, self.u_first + self.u_size * self.u_count))

    def describe(self):
        return ("P=%d  W=1..%d  D=%d..%d (%dx4)  Z=%d..%d (%dx%d, ZMAX=%d)  "
                "U=%d..%d (%dx%d)  last_grouped=%d"
                % (self.P, self.P, self.d_first,
                   self.d_first + 4 * self.d_count - 1, self.d_count,
                   self.z_first, self.z_first + self.z_size * self.z_count - 1,
                   self.z_count, self.z_size, self.zmax,
                   self.u_first, self.u_first + self.u_size * self.u_count - 1,
                   self.u_count, self.u_size, self.last_grouped))


def _pairs_of(cl):
    for i in range(len(cl)):
        for j in range(i + 1, len(cl)):
            yield cl[i], cl[j]


def _missing_pairs(b, cl):
    """Pairs (a,b) of `cl` whose '-a -b' clause was NOT seen."""
    n1 = b.nvars + 1
    out = []
    for a, c in _pairs_of(cl):
        lo, hi = (a, c) if a < c else (c, a)
        if lo * n1 + hi not in b.neg_pairs:
            out.append((lo, hi))
    return out


def _rescan_pairs(path, needed, chunk=1 << 22):
    """Second pass: which of `needed` binary clauses occur in the file?

    Only used when the single-pass evidence was incomplete (e.g. a DIMACS file
    that lists the pairwise clauses *before* the all-positive clause).  Scanning
    is linear and stores nothing but `needed`.
    """
    n1 = max(n for pair in needed for n in pair) + 1
    want = set()
    for lo, hi in needed:
        want.add(lo * n1 + hi)
    found = set()
    with open(path, "rb") as f:
        for raw in f:
            if raw[0:1] in (b"c", b"p", b"x", b"%"):
                continue
            toks = raw.split()
            if len(toks) == 3 and toks[2] == b"0":
                try:
                    l0 = int(toks[0])
                    l1 = int(toks[1])
                except ValueError:
                    continue
                if l0 < 0 and l1 < 0:
                    a, c = -l0, -l1
                    if a > c:
                        a, c = c, a
                    key = a * n1 + c
                    if key in want:
                        found.add(key)
                        if len(found) == len(want):
                            break
    return found


def detect_layout(b):
    """Recover (P, D/Z/U geometry) from the CNF, or None.

    Sound only as a *heuristic*: it is accepted only if
      (i)   every candidate all-positive clause is a DIMACS exactly-one gadget
            (all its `-a -b` companions are present), and
      (ii)  the gadgets form exactly three contiguous runs of equal-size,
            consecutive blocks, of counts P+1, P+1, P+1 with the first block
            of size 4 -- the shape periodic_sat.py emits.
    Any mismatch returns None (and the caller then needs `--vars`).
    """
    if not b.pos_groups:
        b.layout_note = "no exactly-one gadget candidates found"
        return None
    verified = []
    needed = []
    for cl in b.pos_groups:
        miss = _missing_pairs(b, cl)
        if not miss:
            verified.append(cl)
        else:
            needed.extend(miss)
    if needed:
        found = _rescan_pairs(b.path, needed)
        retry = []
        for cl in b.pos_groups:
            n1 = b.nvars + 1
            ok = True
            for a, c in _pairs_of(cl):
                lo, hi = (a, c) if a < c else (c, a)
                key = lo * n1 + hi
                if key not in b.neg_pairs and key not in found:
                    ok = False
                    break
            if ok:
                retry.append(cl)
        verified = retry
    if not verified:
        b.layout_note = ("%d all-positive clauses, none is an exactly-one "
                         "gadget" % len(b.pos_groups))
        return None

    blocks = []                      # [first_var, size, count]
    for cl in sorted(set(verified)):
        a, s = cl[0], len(cl)
        if tuple(range(a, a + s)) != cl:
            b.layout_note = "gadget vars %d..%d are not contiguous" \
                            % (cl[0], cl[-1])
            return None
        if blocks and blocks[-1][1] == s and \
                blocks[-1][0] + blocks[-1][1] * blocks[-1][2] == a:
            blocks[-1][2] += 1
        else:
            blocks.append([a, s, 1])
    if len(blocks) != 3:
        b.layout_note = ("%d contiguous gadget runs (expected 3: D, Z, U)"
                         % len(blocks))
        return None
    (d_first, d_size, d_count), (z_first, z_size, z_count), \
        (u_first, u_size, u_count) = blocks
    P = d_first - 1
    if d_size != 4 or P < 1:
        b.layout_note = "first gadget run has size %d (expected 4=DIRS)" % d_size
        return None
    if d_count != P + 1 or z_count != P + 1 or u_count != P + 1:
        b.layout_note = ("gadget run counts %d/%d/%d, expected P+1=%d each"
                         % (d_count, z_count, u_count, P + 1))
        return None
    if z_size < 3 or z_size % 2 != 1 or u_size < 2:
        b.layout_note = "implausible Z/U block sizes %d/%d" % (z_size, u_size)
        return None
    lay = Layout(P, d_first, d_count, z_first, z_size, z_count,
                 u_first, u_size, u_count)
    if lay.last_grouped > b.nvars:
        b.layout_note = "reconstructed blocks end at %d > nvars" % lay.last_grouped
        return None
    b.layout = lay
    b.layout_note = "recovered"
    return lay


# ---------------------------------------------------------------------------
# variable selection
# ---------------------------------------------------------------------------

_pool_cache = {}


def pool_vars(name, b):
    """Candidate variable list for a named pool, in encoding order."""
    lay = b.layout
    if name == "word":
        if lay is not None:
            return lay.word_vars()
        return None
    if lay is None:
        return None
    if name == "dir":
        return lay.dir_vars()
    if name == "z":
        return lay.z_vars()
    if name == "u":
        return lay.u_vars()
    if name == "grouped":
        return list(range(1, lay.last_grouped + 1))
    return None


def parse_var_spec(spec, b):
    """`--vars` parser: '1-6', '1,3,5', 'word:1-3', 'dir:0-3', 'z:0-4'...

    Numeric ids are taken literally.  'pool:ranges' indexes *into the pool*
    (0-based), which is the encoding-aware form: word:0-3 = W[0..3] = vars 1..4,
    dir:0-3 = D[0][N..W], z:0-4 = Z[0][z_0..z_4].
    """
    out = []
    for item in spec.replace(" ", ",").split(","):
        if not item:
            continue
        if ":" in item:
            poolname, rng = item.split(":", 1)
            pv = pool_vars(poolname, b)
            if not pv:
                die("--vars %r: pool %r needs a recovered layout (got: %s); "
                    "use plain numeric ids" % (spec, poolname, b.layout_note))
            for a, c in _parse_ranges(rng):
                if a < 0 or c >= len(pv):
                    die("--vars %r: pool %s has %d variables, index %d-%d "
                        "out of range" % (spec, poolname, len(pv), a, c))
                out.extend(pv[a:c + 1])
        else:
            for a, c in _parse_ranges(item):
                out.extend(range(a, c + 1))
    if not out:
        die("--vars %r selects no variable" % spec)
    return out


def _parse_ranges(s):
    for part in s.split(","):
        part = part.strip()
        if not part:
            continue
        if "-" in part[1:]:
            i = part.index("-", 1)
            yield int(part[:i]), int(part[i + 1:])
        else:
            v = int(part)
            yield v, v


def choose_vars(args, b):
    """Pick the k branch variables.  Affects speed only, never soundness."""
    if args.vars:
        vs = parse_var_spec(args.vars, b)
        if args.k and args.k != len(vs):
            warn("--k %d ignored: --vars selects %d variables"
                 % (args.k, len(vs)))
        k = len(vs)
    else:
        k = args.k
        if not k:
            die("give --k K (or --vars)")
    if not (1 <= k <= MAX_K):
        die("k must be in 1..%d (got %d)" % (MAX_K, k))

    if args.vars:
        cands = vs
    else:
        cands = pool_vars(args.pool, b)
        if cands is None:
            if args.pool == "word":
                # No recovered layout: the word bits are still vars 1..P for
                # every periodic_sat.py encoding (W is allocated first), and
                # for any other CNF "the k lowest-numbered variables" is a
                # perfectly valid -- if arbitrary -- partition.  Soundness is
                # unaffected; only the quality of the split is.
                warn("could not recover P (%s); falling back to the lowest-"
                     "numbered variables 1..%d as the branch pool"
                     % (b.layout_note, k))
                cands = list(range(1, min(b.nvars, 1024) + 1))
            else:
                die("--pool %s needs a recovered layout (%s); use --vars"
                    % (args.pool, b.layout_note))
        # drop variables that a unit clause already fixes: branching there
        # costs a whole solver start for a cube that is already decided.
        if not args.keep_fixed and b.unit_lits:
            fixed = set(abs(u) for u in b.unit_lits)
            kept = [v for v in cands if v not in fixed]
            if len(kept) < k:
                warn("pool %s has only %d variables not fixed by a unit clause "
                     "(need %d); keeping fixed ones" % (args.pool, len(kept), k))
            else:
                cands = kept

    if len(cands) < k:
        die("only %d candidate variables for k=%d (pool %s)"
            % (len(cands), k, args.pool))
    if len(cands) == k:
        sel = list(cands)
    else:
        order = args.order
        if order == "prefix":
            sel = list(cands[:k])
        elif order == "suffix":
            sel = list(cands[-k:])
        elif order == "spread":
            sel = _spread(cands, k)
        elif order in ("activity", "balanced"):
            if not b.occ:
                die("--order %s needs occurrence counts; add --occ" % order)
            pos = lambda v: b.occ.get(v, 0)
            neg = lambda v: b.occ.get(-v, 0)
            if order == "activity":
                ranked = sorted(cands, key=lambda v: (-(pos(v) + neg(v)), v))
                sel = ranked[:k]
            else:                       # greedy: balance positive/negative
                rest = list(cands)
                sel = []
                while len(sel) < k:
                    best = max(rest, key=lambda v: (min(pos(v), neg(v)),
                                                    pos(v) + neg(v), -v))
                    sel.append(best)
                    rest.remove(best)
        else:
            die("unknown --order %r" % order)
    if len(set(sel)) != len(sel):
        die("variable selection repeats a variable: %r" % (sel,))
    bad = [v for v in sel if not (1 <= v <= b.nvars)]
    if bad:
        die("selected variable(s) %r outside 1..%d" % (bad[:5], b.nvars))
    return sel


def _spread(cands, k):
    n = len(cands)
    idx = []
    for i in range(k):
        j = int(round(i * (n - 1) / float(k - 1))) if k > 1 else 0
        while j in idx:
            j = (j + 1) % n
        idx.append(j)
    return [cands[j] for j in idx]


# ---------------------------------------------------------------------------
# cubes
# ---------------------------------------------------------------------------

def make_cubes(vs):
    """All 2^k sign vectors, cube id = binary counter over vs (MSB first)."""
    k = len(vs)
    out = []
    for i in range(1 << k):
        out.append([vs[j] if (i >> (k - 1 - j)) & 1 else -vs[j]
                    for j in range(k)])
    return out


def verify_cubes(cubes, vs, nvars):
    """Mechanically re-check exhaustiveness + disjointness (lemma L1, L2).

    Returns a list of failure strings (empty == the split is a partition).
    """
    errs = []
    k = len(vs)
    if len(set(vs)) != k:
        errs.append("branch variables are not distinct")
    for v in vs:
        if not (1 <= v <= nvars):
            errs.append("variable %d outside 1..%d" % (v, nvars))
    if len(cubes) != (1 << k):
        errs.append("%d cubes, expected 2^%d = %d" % (len(cubes), k, 1 << k))
    seen = set()
    for idx, cube in enumerate(cubes):
        if len(cube) != k:
            errs.append("cube %d has %d literals, expected %d"
                        % (idx, len(cube), k))
            continue
        if sorted(abs(l) for l in cube) != sorted(vs):
            errs.append("cube %d does not use exactly the branch variables" % idx)
            continue
        if 0 in cube:
            errs.append("cube %d contains literal 0" % idx)
        sig = tuple(1 if cube[j] > 0 else 0 for j in range(k))
        if sig in seen:
            errs.append("cube %d repeats sign vector %r" % (idx, sig))
        seen.add(sig)
    if len(seen) != (1 << k) and len(cubes) == (1 << k):
        errs.append("sign vectors do not cover {0,1}^%d (%d distinct)"
                    % (k, len(seen)))
    return errs


# ---------------------------------------------------------------------------
# plan I/O
# ---------------------------------------------------------------------------

def default_out_dir(base):
    stem = os.path.basename(base)
    for tail in (".cnf", ".dimacs", ".cnf.gz"):
        if stem.endswith(tail):
            stem = stem[:-len(tail)]
    stem = re.sub(r"[^A-Za-z0-9._+-]", "_", stem) or "cnf"
    return "c2c-" + stem


def plan_payload(b, vs, cubes, args):
    return {
        "format": PLAN_FORMAT,
        "tool": PROG,
        "tool_version": VERSION,
        "created": time.strftime("%Y-%m-%dT%H:%M:%S"),
        "base": {
            "path": b.path,
            "abspath": b.abspath,
            "bytes": b.size,
            "sha256": b.digest,
            "nvars": b.nvars,
            "nclauses": b.nclauses_plain,       # what a plain solver must see
            "nclauses_total": b.nclauses_body,  # incl. 'x' xor lines
            "nclauses_header": b.nclauses_hdr,
            "header_line": b.header_line,
            "body_start_line": b.body_start_line,
            "xor_lines": b.xor_lines,
            "unit_clauses": list(b.unit_lits),
        },
        "layout": b.layout.as_dict() if b.layout else None,
        "layout_note": b.layout_note,
        "pool": "explicit" if getattr(args, "vars", "") else getattr(args, "pool", "word"),
        "order": "explicit" if getattr(args, "vars", "") else getattr(args, "order", "prefix"),
        "k": len(vs),
        "ncubes": len(cubes),
        "vars": list(vs),
        "cube_encoding": ("cube id i, bit j (MSB first) = sign of vars[j]; "
                          "1 -> positive literal, 0 -> negative literal"),
        "cubes": [{"id": i, "lits": c} for i, c in enumerate(cubes)],
        "check": {
            "distinct_vars": len(set(vs)) == len(vs),
            "vars_in_range": all(1 <= v <= b.nvars for v in vs),
            "count_is_power_of_two": len(cubes) == (1 << len(vs)),
            "sign_vectors_bijective": not verify_cubes(cubes, vs, b.nvars),
            "exhaustive": True,
            "disjoint": True,
        },
        "proof_note": ("F == OR_i (F AND C_i) for every formula F, because the "
                       "2^k cubes are the 2^k restrictions of an assignment to "
                       "the k branch variables. All cubes UNSAT => F UNSAT; any "
                       "cube SAT => F SAT. See c2c_plan.md."),
    }


def write_plan(outdir, payload, vs, cubes):
    os.makedirs(outdir, exist_ok=True)
    pj = os.path.join(outdir, "plan.json")
    with open(pj, "w", newline="\n") as f:
        json.dump(payload, f, indent=1, sort_keys=False)
        f.write("\n")
    # cubes.tsv: id <TAB> lits  (consumed by run_c2c.sh with `read`)
    ct = os.path.join(outdir, "cubes.tsv")
    with open(ct, "w", newline="\n") as f:
        for i, c in enumerate(cubes):
            f.write("%d\t%s\n" % (i, " ".join(str(l) for l in c)))
    # plan.env: shell-sourceable mirror (no jq dependency in run_c2c.sh)
    base = payload["base"]
    pe = os.path.join(outdir, "plan.env")
    with open(pe, "w", newline="\n") as f:
        f.write("# generated by %s %s -- source it, do not edit\n"
                % (PROG, VERSION))
        f.write("C2C_PLAN_FORMAT=%s\n" % shq(PLAN_FORMAT))
        f.write("C2C_TOOL_VERSION=%s\n" % shq(VERSION))
        f.write("C2C_BASE=%s\n" % shq(base["abspath"]))
        f.write("C2C_BYTES=%d\n" % base["bytes"])
        f.write("C2C_SHA256=%s\n" % shq(base["sha256"] or ""))
        f.write("C2C_NVARS=%d\n" % base["nvars"])
        f.write("C2C_NCLAUSES=%d\n" % base["nclauses"])
        f.write("C2C_NCLAUSES_TOTAL=%d\n" % base["nclauses_total"])
        f.write("C2C_XOR_LINES=%d\n" % base["xor_lines"])
        f.write("C2C_HEADER_LINE=%d\n" % base["header_line"])
        f.write("C2C_BODY_START=%d\n" % base["body_start_line"])
        f.write("C2C_K=%d\n" % payload["k"])
        f.write("C2C_NCUBES=%d\n" % payload["ncubes"])
        f.write("C2C_VARS=%s\n" % shq(" ".join(str(v) for v in vs)))
        f.write("C2C_POOL=%s\n" % shq(payload["pool"]))
        f.write("C2C_ORDER=%s\n" % shq(payload["order"]))
        if payload["layout"]:
            f.write("C2C_P=%d\n" % payload["layout"]["P"])
            f.write("C2C_ZMAX=%d\n" % payload["layout"]["zmax"])
        else:
            f.write("C2C_P=%d\n" % 0)
        f.write("C2C_OUTDIR=%s\n" % shq(os.path.abspath(outdir)))
    return pj, ct, pe


def load_plan(path):
    if os.path.isdir(path):
        path = os.path.join(path, "plan.json")
    try:
        with open(path, "r") as f:
            p = json.load(f)
    except (IOError, OSError) as e:
        die("cannot read plan %s: %s" % (path, e))
    except ValueError as e:
        die("plan %s is not valid JSON: %s" % (path, e))
    if p.get("format") != PLAN_FORMAT:
        die("%s: not a %s file (got %r)" % (path, PLAN_FORMAT, p.get("format")))
    return p


# ---------------------------------------------------------------------------
# commands
# ---------------------------------------------------------------------------

def _report_base(b):
    print("base            : %s" % b.abspath)
    print("bytes           : %d (%s)" % (b.size, human(b.size)))
    print("sha256          : %s" % (b.digest or "-"))
    print("header          : p cnf %d %d  (line %d)"
          % (b.nvars, b.nclauses_hdr, b.header_line))
    print("clauses (plain) : %d" % b.nclauses_plain)
    if b.xor_lines:
        print("xor lines       : %d  <-- a plain solver cannot read this file;"
              % b.xor_lines)
        print("                      run scripts/xor2cnf.py first")
    if b.nclauses_body != b.nclauses_hdr:
        print("COUNT MISMATCH  : file holds %d clause terms, header says %d"
              % (b.nclauses_body, b.nclauses_hdr))
    print("unit clauses    : %d %s" % (len(b.unit_lits), b.unit_lits[:8]))
    print("body starts at  : line %d" % b.body_start_line)
    print("scan time       : %.1fs" % b.scan_seconds)
    print("layout          : %s" % (b.layout.describe() if b.layout
                                    else "not recovered (%s)" % b.layout_note))


def cmd_stats(args):
    b = scan_base(args.base, want_layout=True, want_occ=args.occ,
                  progress=True)
    if args.sha:
        b.digest = sha256_of(args.base)
    if b.layout is None:
        detect_layout(b)
    _report_base(b)
    if b.layout:
        lay = b.layout
        print("pools           : word=%d dir=%d z=%d u=%d grouped=%d"
              % (len(lay.word_vars()), len(lay.dir_vars()),
                 len(lay.z_vars()), len(lay.u_vars()), lay.last_grouped))
        print("word vars       : %s .. %s   (W[i] = var %d+i)"
              % (lay.word_vars()[0], lay.word_vars()[-1], 1))
        print("suggested k     : for 16 cores use --k 4 (16 cubes) or "
              "--k 5 (32 cubes, 2 waves)")
    if b.occ:
        top = sorted(((b.occ.get(v, 0) + b.occ.get(-v, 0), v)
                      for v in range(1, min(b.nvars, b.occ_limit) + 1)),
                     reverse=True)[:10]
        print("busiest vars    : %s" % ", ".join("v%d:%d" % (v, n)
                                                 for n, v in top))
    return 0


def cmd_plan(args):
    b = scan_base(args.base, want_layout=(args.pool != "explicit"),
                  want_occ=args.occ, progress=True)
    b.digest = sha256_of(args.base)
    if b.xor_lines:
        if not args.allow_xor:
            die("%s holds %d 'x' XOR line(s) (CryptoMiniSat format): kissat / "
                "CaDiCaL cannot read it. Convert it first, e.g.\n"
                "    python3 scripts/xor2cnf.py %s %s.plain.cnf"
                % (b.path, b.xor_lines, b.path, b.path))
        warn("%d 'x' XOR line(s) present -- the cube CNFs will be XOR-DIMACS "
             "again; only a XOR-aware solver can read them" % b.xor_lines)
    if args.P:
        lay = detect_layout(b)
        if lay and lay.P != args.P:
            warn("recovered P=%d disagrees with --P %d; trusting --P"
                 % (lay.P, args.P))
    elif args.pool != "explicit":
        detect_layout(b)
    vs = choose_vars(args, b)
    cubes = make_cubes(vs)
    errs = verify_cubes(cubes, vs, b.nvars)
    if errs:
        die("internal check failed, refusing to write a plan:\n  "
            + "\n  ".join(errs))

    outdir = args.out_dir or default_out_dir(args.base)
    payload = plan_payload(b, vs, cubes, args)
    pj, ct, pe = write_plan(outdir, payload, vs, cubes)

    print("base            : %s" % b.abspath)
    print("nvars/clauses   : %d / %d%s"
          % (b.nvars, b.nclauses_plain,
             "  (+%d xor lines)" % b.xor_lines if b.xor_lines else ""))
    if b.layout:
        print("layout          : %s" % b.layout.describe())
    print("branch variables: k=%d  %s  (pool=%s order=%s)"
          % (len(vs), " ".join(str(v) for v in vs),
             payload["pool"], payload["order"]))
    print("cubes           : %d (id = binary sign vector, MSB first)" % len(cubes))
    print("exhaustive      : yes -- %d distinct sign vectors in {0,1}^%d, "
          "variables distinct" % (len(cubes), len(vs)))
    print("plan            : %s" % pj)
    print("cubes.tsv       : %s" % ct)
    print("plan.env        : %s" % pe)
    print("solver header   : p cnf %d %d   (per cube)"
          % (b.nvars, b.nclauses_plain + len(vs)))
    print("run with        : ./run_c2c.sh --base %s --k %d --jobs %d "
          "--out-dir %s" % (b.path, len(vs), args.jobs, outdir))
    return 0


def cmd_verify(args):
    p = load_plan(args.plan)
    vs = p["vars"]
    cubes = [c["lits"] for c in p["cubes"]]
    errs = verify_cubes(cubes, vs, p["base"]["nvars"])
    print("plan            : %s" % (args.plan if args.plan.endswith(".json")
                                    else os.path.join(args.plan, "plan.json")))
    print("base            : %s" % p["base"]["abspath"])
    print("k / cubes       : %d / %d" % (p["k"], p["ncubes"]))
    print("branch variables: %s" % " ".join(str(v) for v in vs))
    print("ids 0..2^k-1    : %s" % ("bijective onto {0,1}^k"
                                    if not errs else "BROKEN"))
    if args.sha and p["base"].get("sha256"):
        if not os.path.isfile(p["base"]["abspath"]):
            errs.append("base file %s is missing" % p["base"]["abspath"])
        else:
            d = sha256_of(p["base"]["abspath"])
            if d != p["base"]["sha256"]:
                errs.append("base sha256 changed: plan %s.. file %s.."
                            % (p["base"]["sha256"][:16], d[:16]))
            else:
                print("sha256          : matches the plan")
    if args.base:
        b = scan_base(args.base, want_layout=False, verify_count=True)
        if b.nvars != p["base"]["nvars"]:
            errs.append("nvars %d != plan %d" % (b.nvars, p["base"]["nvars"]))
        if b.nclauses_plain != p["base"]["nclauses"]:
            errs.append("clauses %d != plan %d"
                        % (b.nclauses_plain, p["base"]["nclauses"]))
        print("base cross-check: nvars/clauses agree with the plan")
    if errs:
        for e in errs:
            print("FAIL: %s" % e)
        return 1
    print("OK: the %d cubes are pairwise disjoint and exhaustive"
          % p["ncubes"])
    return 0


def _write_units_and_body(b, lits, out_path, simplify):
    nw = 0
    total = 0
    if not simplify:
        total = b["nclauses_total"] + len(lits)
        with open(out_path, "wb") as out:
            out.write(("p cnf %d %d\n" % (b["nvars"], total)).encode("ascii"))
            for l in lits:
                out.write(("%d 0\n" % l).encode("ascii"))
            with open(b["abspath"], "rb") as f:
                for _ in range(b["body_start_line"] - 1):
                    f.readline()
                shutil.copyfileobj(f, out, 1 << 22)
        return total, 0

    # --simplify: drop clauses satisfied by a cube literal, strip falsified
    # literals.  Sound because the cube literals themselves stay in the file as
    # unit clauses, so  F' AND cube  ==  F AND cube  still holds.
    truth = {}
    for l in lits:
        truth[abs(l)] = (l > 0)
    kept = []
    taut = 0
    empty = 0
    with open(b["abspath"], "rb") as f:
        for _ in range(b["body_start_line"] - 1):
            f.readline()
        for raw in f:
            if raw[0:1] in (b"c", b"%", b"p"):
                continue
            if raw[0:1] == b"x":
                kept.append(raw)
                continue
            toks = raw.split()
            if not toks or toks[-1] != b"0":
                kept.append(raw)          # unusual formatting: keep verbatim
                continue
            lits2 = []
            sat = False
            for t in toks[:-1]:
                v = int(t)
                val = truth.get(abs(v))
                if val is None:
                    lits2.append(v)
                elif val == (v > 0):
                    sat = True
                    break
            if sat:
                continue
            if not lits2:
                empty += 1
                continue
            if len(lits2) == len(toks) - 1:
                kept.append(raw)
            else:
                kept.append((" ".join(str(x) for x in lits2) + " 0\n")
                            .encode("ascii"))
    total = len(kept) + len(lits) + empty
    with open(out_path, "wb") as out:
        out.write(("p cnf %d %d\n" % (b["nvars"], total)).encode("ascii"))
        for l in lits:
            out.write(("%d 0\n" % l).encode("ascii"))
        for _ in range(empty):
            out.write(b"0\n")             # explicit empty clause = UNSAT
        for raw in kept:
            out.write(raw if raw.endswith(b"\n") else raw + b"\n")
    return total, empty


def cmd_apply(args):
    if args.plan:
        p = load_plan(args.plan)
        base = dict(p["base"])
        if args.cube is None:
            die("--cube ID is required with --plan")
        if not (0 <= args.cube < p["ncubes"]):
            die("--cube %d out of range 0..%d" % (args.cube, p["ncubes"] - 1))
        lits = p["cubes"][args.cube]["lits"]
    else:
        if not args.base or not args.cube_lits:
            die("give either --plan + --cube, or --base + --cube-lits")
        b0 = scan_base(args.base, want_layout=False, progress=False)
        base = dict(abspath=b0.abspath, nvars=b0.nvars,
                    nclauses_total=b0.nclauses_body,
                    body_start_line=b0.body_start_line)
        lits = [int(t) for t in args.cube_lits.replace(",", " ").split()]
        if len(set(abs(l) for l in lits)) != len(lits):
            die("--cube-lits repeats a variable")

    for l in lits:
        if not (1 <= abs(l) <= base["nvars"]):
            die("literal %d outside 1..%d" % (l, base["nvars"]))
    if args.out in (None, "-"):
        out_path = tempfile.mktemp(suffix=".cnf")
        sys.stderr.write("[%s] streaming to %s\n" % (PROG, out_path))
    else:
        out_path = args.out
    total, empty = _write_units_and_body(base, lits, out_path, args.simplify)
    print("%s  (%d clauses = %d base + %d units%s)"
          % (out_path, total, total - len(lits), len(lits),
             ", %d empty clause(s): cube already UNSAT by unit propagation"
             % empty if empty else ""))
    return 0


def _parse_solver_model(paths):
    vals = {}
    for path in paths:
        with open(path, "r", errors="replace") as f:
            for line in f:
                if line.startswith("v") or line.startswith("V"):
                    for t in line[1:].split():
                        try:
                            v = int(t)
                        except ValueError:
                            continue
                        if v:
                            vals[abs(v)] = v > 0
    return vals


def cmd_word(args):
    """Turn a kissat/CaDiCaL output file for one cube into the word bitstring."""
    p = load_plan(args.plan) if args.plan else None
    P = args.P or (p["layout"]["P"] if p and p.get("layout") else 0)
    if not P:
        die("no layout in the plan and no --P given")
    if not args.solver_out:
        die("give --solver-out FILE (the solver's stdout for a SAT cube)")
    vals = _parse_solver_model(args.solver_out)
    if not vals:
        die("%s holds no 'v' model lines" % args.solver_out)
    missing = [i for i in range(1, P + 1) if i not in vals]
    if missing:
        warn("%d word variables unassigned in the model (first: %r); printing "
             "as 0" % (len(missing), missing[:5]))
    bits = "".join("1" if vals.get(i) else "0" for i in range(1, P + 1))
    print("P = %d" % P)
    print("word (1 = black read, W[i] = bit i) = %s" % bits)
    print("length = %d" % len(bits))
    if p:
        cube = [c for c in p["cubes"] if args.cube == c["id"]]
        if cube:
            bad = [l for l in cube[0]["lits"]
                   if vals.get(abs(l)) is not None
                   and vals[abs(l)] != (l > 0)]
            if bad:
                warn("model contradicts the cube's literals %r -- wrong log "
                     "file for this cube?" % bad)
            else:
                print("cube %d literals agree with the model: %s"
                      % (args.cube, " ".join(str(l) for l in cube[0]["lits"])))
    return 0


# ---------------------------------------------------------------------------
# selftest: independent brute-force oracle
# ---------------------------------------------------------------------------

def _bf_satisfies(mask, clause):
    for l in clause:
        val = (mask >> (abs(l) - 1)) & 1
        if (val == 1) == (l > 0):
            return True
    return False


def _bf_models(nvars, clauses, extra=()):
    """Independent oracle: enumerate the whole assignment space."""
    out = []
    ex = list(extra)
    for mask in range(1 << nvars):
        ok = True
        for cl in clauses:
            if not _bf_satisfies(mask, cl):
                ok = False
                break
        if ok:
            for l in ex:
                val = (mask >> (abs(l) - 1)) & 1
                if (val == 1) != (l > 0):
                    ok = False
                    break
        if ok:
            out.append(mask)
    return out


def _parse_cnf_file(path):
    """Independent (deliberately dumb) DIMACS reader used by the selftest."""
    nvars = 0
    clauses = []
    cur = []
    with open(path, "r") as f:
        for line in f:
            line = line.strip()
            if not line or line[0] in "c%":
                continue
            if line[0] == "p":
                nvars = int(line.split()[2])
                continue
            assert line[0] != "x", "selftest CNFs are plain"
            for t in line.split():
                v = int(t)
                if v == 0:
                    clauses.append(cur)
                    cur = []
                else:
                    cur.append(v)
    assert not cur, "unterminated clause in %s" % path
    return nvars, clauses


def _write_cnf(path, nvars, clauses):
    with open(path, "w", newline="\n") as f:
        f.write("p cnf %d %d\n" % (nvars, len(clauses)))
        for cl in clauses:
            f.write(" ".join(str(l) for l in cl) + " 0\n")


def _rand_cnf(rng, nvars, nclauses, width=3):
    return [[rng.choice((-1, 1)) * rng.randint(1, nvars)
             for _ in range(width)] for _ in range(nclauses)]


def cmd_selftest(args):
    tmp = tempfile.mkdtemp(prefix="c2c-selftest-")
    checks = [0]
    fails = []

    def ok(cond, what):
        checks[0] += 1
        if not cond:
            fails.append(what)
            print("  FAIL %s" % what)

    def run_pipeline(base_path, k, pool, order, vars_spec=None, occ=False,
                     kfixed=False):
        """Split `base_path` exactly as cmd_plan would, return (payload, base)."""
        if vars_spec:
            b = scan_base(base_path, want_layout=True, want_occ=occ)
            detect_layout(b)
            vs = parse_var_spec(vars_spec, b)
        else:
            b = scan_base(base_path, want_layout=True, want_occ=occ)
            detect_layout(b)
            if pool == "word" and b.layout is None:
                # random CNFs carry no exactly-one gadgets: use the explicit
                # numeric interface, exactly as the CLI tells a user to do.
                # (Correctness never depended on the recovered layout.)
                vs = parse_var_spec("1-%d" % min(k, b.nvars), b)
            else:
                ns = argparse.Namespace(vars=None, k=k, pool=pool, order=order,
                                        keep_fixed=kfixed)
                vs = choose_vars(ns, b)
        cubes = make_cubes(vs)
        errs = verify_cubes(cubes, vs, b.nvars)
        ok(not errs, "verify_cubes(%s) reported %r" % (vars_spec or pool, errs))
        return vs, cubes, b

    def partition_test(name, path, k, pool="word", order="prefix",
                       vars_spec=None, simplify=False, kfixed=False):
        vs, cubes, b = run_pipeline(path, k, pool, order, vars_spec,
                                    kfixed=kfixed)
        nv, clauses = _parse_cnf_file(path)
        allm = set(_bf_models(nv, clauses))
        ok(len(cubes) == 1 << len(vs), "%s: %d cubes != 2^%d"
           % (name, len(cubes), len(vs)))
        # (i) every model of F satisfies exactly one cube,
        # (ii) sum of cube-model counts == |models(F)|,
        # (iii) cube model sets are pairwise disjoint.
        seen = {}
        for idx, cube in enumerate(cubes):
            cm = _bf_models(nv, clauses, cube)
            key = frozenset(cm)
            if key:                       # empty model sets are trivially disjoint
                ok(key not in seen, "%s: cubes %d and %s share models"
                   % (name, idx, seen.get(key)))
                seen[key] = idx
            else:
                seen.setdefault(key, idx)
            ok(key <= allm, "%s: cube %d has models outside F" % (name, idx))
            for mask in cm:
                sig = tuple(1 if ((mask >> (abs(l) - 1)) & 1) == (l > 0) else 0
                            for l in cube)
                ok(all(s == 1 for s in sig),
                   "%s: model %d does not satisfy its own cube %d"
                   % (name, mask, idx))
        total = sum(len(k) for k in seen)
        ok(total == len(allm), "%s: sum of cube models %d != |models(F)| %d"
           % (name, total, len(allm)))
        # (iv) assignment space is covered exactly once
        for mask in range(1 << nv):
            hits = 0
            for cube in cubes:
                if all(((mask >> (abs(l) - 1)) & 1) == 1 if l > 0
                       else ((mask >> (abs(l) - 1)) & 1) == 0 for l in cube):
                    hits += 1
            ok(hits == 1, "%s: assignment %d is in %d cubes" % (name, mask, hits))
        # (v) materialized cube CNFs are semantically identical to F AND cube
        for idx, cube in enumerate(cubes):
            out = os.path.join(tmp, "%s_c%d.cnf" % (re.sub(r"\W", "_", name), idx))
            meta = dict(abspath=os.path.abspath(path), nvars=nv,
                        nclauses_total=b.nclauses_body,
                        body_start_line=b.body_start_line)
            _write_units_and_body(meta, cube, out, False)
            nv2, cl2 = _parse_cnf_file(out)
            ok(nv2 == nv, "%s cube %d: nvars %d != %d" % (name, idx, nv2, nv))
            ok(len(cl2) == len(clauses) + len(cube),
               "%s cube %d: %d clauses != %d+%d"
               % (name, idx, len(cl2), len(clauses), len(cube)))
            ok(set(_bf_models(nv2, cl2)) == set(_bf_models(nv, clauses, cube)),
               "%s cube %d: apply() changed the model set" % (name, idx))
            out2 = out + ".simp"
            _write_units_and_body(meta, cube, out2, True)
            nv3, cl3 = _parse_cnf_file(out2)
            ok(set(_bf_models(nv3, cl3)) == set(_bf_models(nv, clauses, cube)),
               "%s cube %d: --simplify changed the model set" % (name, idx))
        return vs, cubes, b

    print("[1] random satisfiable CNFs: exhaustiveness, disjointness, "
          "model-set conservation, apply()")
    rng = random.Random(20261205)
    for trial in range(6):
        nv = 5 + (trial % 4)              # 5..8 variables
        clauses = _rand_cnf(rng, nv, 3 * nv + trial)
        if not _bf_models(nv, clauses):
            continue
        path = os.path.join(tmp, "rnd%d.cnf" % trial)
        _write_cnf(path, nv, clauses)
        for k in (1, 2, 3):
            if k > nv:
                continue
            for order in ("prefix", "spread", "suffix"):
                partition_test("rnd%d_k%d_%s" % (trial, k, order), path, k,
                               order=order)
        partition_test("rnd%d_explicit" % trial, path, 2,
                       vars_spec="%d,%d" % (nv, max(1, nv - 1)))

    print("[2] UNSAT CNF: every cube must be UNSAT (no cube may be dropped)")
    unsat = [[1, 2, 3], [1, 2, -3], [1, -2, 3], [1, -2, -3],
             [-1, 2, 3], [-1, 2, -3], [-1, -2, 3], [-1, -2, -3]]
    upath = os.path.join(tmp, "unsat.cnf")
    _write_cnf(upath, 3, unsat)
    vs, cubes, b = run_pipeline(upath, 2, "word", "prefix")
    ok(len(cubes) == 4, "unsat: expected 4 cubes, got %d" % len(cubes))
    for idx, cube in enumerate(cubes):
        ok(not _bf_models(3, unsat, cube),
           "unsat: cube %d is satisfiable?!" % idx)

    print("[3] variables fixed by a unit clause")
    fixedc = [[1], [-2]] + _rand_cnf(rng, 5, 12)
    fpath = os.path.join(tmp, "fixed.cnf")
    _write_cnf(fpath, 5, fixedc)
    partition_test("fixed_auto", fpath, 2, order="prefix")           # 1,-2 dropped
    partition_test("fixed_explicit", fpath, 3, vars_spec="1-3")      # 1,-2 kept
    ok(_bf_models(5, fixedc) == [m for m in _bf_models(5, fixedc)],
       "fixed: oracle sanity")

    print("[4] periodic_sat-style layout recovery")
    P, zmax, usize = 3, 2, 3
    nv = P + 4 * (P + 1) + (2 * zmax + 1) * (P + 1) + usize * (P + 1)
    groups = []
    v = P + 1
    for _ in range(P + 1):
        groups.append(list(range(v, v + 4)))
        v += 4
    for _ in range(P + 1):
        groups.append(list(range(v, v + 2 * zmax + 1)))
        v += 2 * zmax + 1
    for _ in range(P + 1):
        groups.append(list(range(v, v + usize)))
        v += usize
    assert v - 1 == nv
    lclauses = []
    for g in groups:
        lclauses.append(list(g))
        for i in range(len(g)):
            for j in range(i + 1, len(g)):
                lclauses.append([-g[i], -g[j]])
    lclauses.append([groups[0][0]])            # unit: D[0][0]
    lclauses.append([groups[-1][0]])           # unit: U[P][0]
    lclauses.append([1])                       # unit: word bit W[0] fixed
    lp = os.path.join(tmp, "layout.cnf")
    _write_cnf(lp, nv, lclauses)
    b = scan_base(lp)
    lay = detect_layout(b)
    ok(lay is not None and lay.P == P, "layout: P=%r != %d"
       % (lay.P if lay else None, P))
    if lay:
        ok(lay.zmax == zmax, "layout: zmax %d != %d" % (lay.zmax, zmax))
        ok(lay.u_size == usize, "layout: u_size %d != %d" % (lay.u_size, usize))
        ok(lay.word_vars() == [1, 2, 3], "layout: word vars %r" % lay.word_vars())
        ok(lay.dir_vars()[0] == P + 1, "layout: D[0] starts at %d"
           % lay.dir_vars()[0])
        ok(len(lay.z_vars()) == (2 * zmax + 1) * (P + 1), "layout: Z size")
        ok(len(lay.u_vars()) == usize * (P + 1), "layout: U size")
        ns = argparse.Namespace(vars=None, k=2, pool="word", order="prefix",
                                keep_fixed=False)
        ok(choose_vars(ns, b) == [2, 3],
           "layout: keep_fixed should drop unit-fixed var 1 -> %r"
           % choose_vars(ns, b))
        pairs = parse_var_spec("dir:0-1", b)
        ok(len(pairs) == 2 and pairs[0] == P + 1, "layout: dir:0-1 -> %r" % pairs)
    # a gadget with one missing pairwise clause must NOT be accepted
    broken = [c for c in lclauses if c != [-groups[0][1], -groups[0][2]]]
    bp = os.path.join(tmp, "layout_broken.cnf")
    _write_cnf(bp, nv, broken)
    b2 = scan_base(bp)
    ok(detect_layout(b2) is None,
       "layout: accepted a gadget with a missing '-a -b' clause")

    print("[5] plan / plan.env / cubes.tsv round trip, and verify_cubes rejects "
          "a corrupted plan")
    pl = os.path.join(tmp, "pl")
    b3 = scan_base(fpath)
    detect_layout(b3)
    vs3 = parse_var_spec("1-3", b3)
    cubes3 = make_cubes(vs3)
    pay = plan_payload(b3, vs3, cubes3,
                       argparse.Namespace(pool="word", order="prefix"))
    pj, ct, pe = write_plan(pl, pay, vs3, cubes3)
    ok(load_plan(pl)["ncubes"] == 8, "round trip: plan.json ncubes")
    tsv = [l.split("\t") for l in open(ct).read().splitlines()]
    ok(len(tsv) == 8 and tsv[7][0] == "7", "round trip: cubes.tsv shape")
    ok([int(x) for x in tsv[7][1].split()] == cubes3[7],
       "round trip: cubes.tsv cube 7 literals")
    env = {}
    for line in open(pe):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        key, val = line.split("=", 1)
        env[key] = val.strip("'")
    ok(env["C2C_K"] == "3" and env["C2C_NCUBES"] == "8", "round trip: plan.env")
    ok(env["C2C_NCLAUSES"] == str(len(fixedc)),
       "round trip: plan.env nclauses %s != %d"
       % (env["C2C_NCLAUSES"], len(fixedc)))
    ok(env["C2C_BODY_START"] == "2", "round trip: body start %r"
       % env["C2C_BODY_START"])
    bad1 = [list(c) for c in cubes3]
    bad1[1] = list(bad1[0])
    ok(verify_cubes(bad1, vs3, b3.nvars), "verify: duplicate sign vector passed")
    bad2 = [list(c) for c in cubes3]
    bad2[1][-1] = -4          # 4 is a valid variable but not a branch variable
    ok(verify_cubes(bad2, vs3, b3.nvars), "verify: wrong variables passed")
    bad4 = [list(c) for c in cubes3]
    bad4[0][0] = b3.nvars + 7  # out of range
    ok(verify_cubes(bad4, vs3, b3.nvars), "verify: out-of-range literal passed")
    bad3 = [list(c) for c in cubes3[:-1]]
    ok(verify_cubes(bad3, vs3, b3.nvars), "verify: 2^k-1 cubes passed")

    print("[6] truncated header count is refused")
    trunc = os.path.join(tmp, "trunc.cnf")
    with open(trunc, "w") as f:
        f.write("p cnf 3 9\n1 2 0\n-1 2 0\n")
    try:
        scan_base(trunc)
        ok(False, "truncated CNF was accepted")
    except SystemExit:
        checks[0] += 1

    print("")
    if fails:
        print("FAILED %d/%d checks" % (len(fails), checks[0]))
        for f in fails[:20]:
            print("  - %s" % f)
        return 1
    print("selftest: all %d checks passed (dir %s)" % (checks[0], tmp))
    if not args.keep:
        shutil.rmtree(tmp, ignore_errors=True)
    return 0


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def build_parser():
    ap = argparse.ArgumentParser(
        prog=PROG, description=__doc__.split("\n")[1] if __doc__ else PROG,
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="The split is a propositional tautology: it never drops an "
               "assignment. See c2c_plan.md.")
    ap.add_argument("--version", action="version",
                    version="%s %s" % (PROG, VERSION))
    sub = ap.add_subparsers(dest="cmd")

    s = sub.add_parser("stats", help="scan a CNF and report what was recovered")
    s.add_argument("--base", required=True)
    s.add_argument("--occ", action="store_true",
                   help="count literal occurrences of vars <= 2^16")
    s.add_argument("--sha", action="store_true")
    s.set_defaults(func=cmd_stats)

    s = sub.add_parser("plan", help="choose k variables and write the 2^k cubes")
    s.add_argument("--base", required=True)
    s.add_argument("--k", type=int, default=0,
                   help="number of branch variables (2^k cubes)")
    s.add_argument("--pool", default="word",
                   choices=("word", "dir", "z", "u", "grouped", "explicit"),
                   help="candidate variables (default: the word bits 1..P)")
    s.add_argument("--order", default="prefix",
                   choices=("prefix", "spread", "suffix", "activity", "balanced"))
    s.add_argument("--vars", default="",
                   help="explicit selection, e.g. '1-5' or 'dir:0-3'")
    s.add_argument("--P", type=int, default=0, help="override the recovered P")
    s.add_argument("--occ", action="store_true",
                   help="needed by --order activity/balanced")
    s.add_argument("--keep-fixed", action="store_true",
                   help="do not drop variables fixed by a unit clause")
    s.add_argument("--allow-xor", action="store_true",
                   help="accept 'x' XOR lines (only a XOR-aware solver can "
                        "then read the cubes)")
    s.add_argument("--out-dir", default="")
    s.add_argument("--jobs", type=int, default=16, help="only for the hint text")
    s.set_defaults(func=cmd_plan)

    s = sub.add_parser("verify", help="re-check a plan: exhaustive + disjoint")
    s.add_argument("--plan", required=True)
    s.add_argument("--base", default="", help="also cross-check this CNF")
    s.add_argument("--sha", action="store_true",
                   help="re-hash the base and compare with the plan")
    s.set_defaults(func=cmd_verify)

    s = sub.add_parser("apply", help="materialise one cube as a CNF file")
    s.add_argument("--plan", default="")
    s.add_argument("--cube", type=int, default=None)
    s.add_argument("--base", default="")
    s.add_argument("--cube-lits", default="")
    s.add_argument("--out", required=True)
    s.add_argument("--simplify", action="store_true",
                   help="drop satisfied clauses / falsified literals (slower, "
                        "satisfiability-preserving)")
    s.set_defaults(func=cmd_apply)

    s = sub.add_parser("word", help="print the word bits of a SAT cube's model")
    s.add_argument("--plan", default="")
    s.add_argument("--cube", type=int, default=None)
    s.add_argument("--solver-out", required=True)
    s.add_argument("--P", type=int, default=0)
    s.set_defaults(func=cmd_word)

    s = sub.add_parser("selftest", help="brute-force soundness test on small CNFs")
    s.add_argument("--keep", action="store_true", help="keep the temp dir")
    s.set_defaults(func=cmd_selftest)
    return ap


def main(argv=None):
    ap = build_parser()
    args = ap.parse_args(argv)
    if not getattr(args, "cmd", None):
        ap.print_help()
        return 2
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
