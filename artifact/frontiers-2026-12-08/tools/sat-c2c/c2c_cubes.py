#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
c2c_split.py -- Cube-and-Conquer splitter for the Langton's-Ant periodic-word
SAT encodings (and for any plain DIMACS CNF).

Pure Python 3 standard library only: copy this single file anywhere and run it.
No numpy, no pysat, no external solver needed for the *splitting* step.

    python3 c2c_split.py stats  --base p104_block_plain.cnf
    python3 c2c_split.py split  --base p104_block_plain.cnf --cubes 64 \
                                --vars word --order prefix --out-dir cubes104
    python3 c2c_split.py cover  --dir cubes104
    python3 c2c_split.py status --dir cubes104
    python3 c2c_split.py apply  --base base.cnf --cube cubes/cube_0007.cube --out one.cnf

The mathematical content (what is proved, and under which hypotheses) is in
`c2c_plan.md` next to this file.  The short version:

  (1) CUBE EXHAUSTIVENESS (unconditional theorem, machine-checked by `cover`).
      The frontier of a binary split tree is a partition of the whole assignment
      space.  With leaves c_1..c_N and any formula F:
          F  ==  OR_{i=1..N} (F AND c_i)          (as propositional formulas)
      Hence  all c_i UNSAT  ==>  F UNSAT,  and  some c_i SAT ==> F SAT.
      Cubes are *disjoint*, so a split into N parts does exactly N parts of work,
      never more, never duplicating.

  (2) SYMMETRY BREAKING (conditional; opt-in, see `--symbreak` / c2c_plan.md).
      `min-rot` adds the necklace (lexicographically minimal rotation) constraint
      on the word bits.  It preserves SAT/UNSAT *provided* the encoding's bounded
      position box is transparent under the phase-anchored re-anchoring that a
      word rotation induces.  That hypothesis is NOT checkable from the CNF
      alone, so `min-rot` is off by default and every artifact it produces is
      marked `"conditional": true`.

Exit status of `split` is 0 on success.  Nothing here ever modifies the input.
"""

from __future__ import annotations

import argparse
import array
import heapq
import json
import os
import random
import sys
import time

PROG = "c2c_split.py"
VERSION = "1.0"

# ----------------------------------------------------------------------------
# small helpers
# ----------------------------------------------------------------------------


def die(msg, code=2):
    sys.stderr.write("%s: error: %s\n" % (PROG, msg))
    raise SystemExit(code)


def warn(msg):
    sys.stderr.write("%s: warning: %s\n" % (PROG, msg))


def info(msg):
    sys.stderr.write("%s: %s\n" % (PROG, msg))
    sys.stderr.flush()


def count_terminators(blob):
    """Number of DIMACS clause terminators (tokens that are exactly "0").

    Robust against CRLF line endings, which the archived CNFs actually use.
    """
    n = 0
    for word in blob.replace(b"\r", b" ").split(b"\n"):
        toks = word.split()
        if toks and toks[-1] == b"0":
            n += 1
    return n


def human(n):
    for unit in ("", "k", "M", "G", "T"):
        if abs(n) < 1000.0:
            return ("%d%s" % (n, unit)) if unit == "" else ("%.2f%s" % (n, unit))
        n /= 1000.0
    return "%.2fP" % n


# ----------------------------------------------------------------------------
# DIMACS scanning / layout detection
# ----------------------------------------------------------------------------

SMALL_VAR_LIMIT = 8000  # clauses whose variables are all <= this are kept for
#                          structural (one-hot group) detection


class Header:
    __slots__ = ("nvars", "nclauses", "raw", "path")

    def __init__(self, nvars, nclauses, raw, path):
        self.nvars = nvars
        self.nclauses = nclauses
        self.raw = raw
        self.path = path


def read_header(path):
    """Read only the 'p cnf V C' line (returns Header).  Cheap: one small read."""
    with open(path, "rb") as f:
        for _ in range(64):
            line = f.readline()
            if not line:
                break
            s = line.strip()
            if not s or s[:1] == b"c":
                continue
            if s[:1] == b"p":
                tok = s.split()
                if len(tok) < 4 or tok[1] != b"cnf":
                    die("unsupported header %r in %s" % (s[:60], path))
                return Header(int(tok[2]), int(tok[3]), s, path)
    die("no 'p cnf' header found in %s" % path)


def scan_cnf(path, keep_small=True, limit=SMALL_VAR_LIMIT, progress=True):
    """One streaming pass.  Returns a dict with the structure we care about.

    keys: hdr, clauses_seen, xors, xors_seen, units, small (list of tuples),
          lits, lenhist, first_unit_phase
    """
    hdr = read_header(path)
    clauses = 0
    xors = []
    units = []
    small = []
    nlits = 0
    lenhist = {}
    t0 = time.time()
    with open(path, "rb") as f:
        for line in f:
            if not line:
                continue
            c = line[0]
            if c == 112:  # 'p'
                continue
            if c == 99:  # 'c'
                continue
            if c == 120:  # 'x'  -> CryptoMiniSat / ParaFROST XOR line: XOR(lits)=1
                toks = line[1:].split()
                if toks and toks[-1] == b"0":
                    toks.pop()
                xors.append(tuple(int(t) for t in toks))
                continue
            toks = line.split()
            if toks and toks[-1] == b"0":
                toks.pop()
            if not toks:
                continue
            clauses += 1
            n = len(toks)
            nlits += n
            lenhist[n] = lenhist.get(n, 0) + 1
            if n == 1:
                units.append(int(toks[0]))
            elif keep_small and n <= 600:
                # keep only clauses entirely inside the small variable window
                big = 0
                for t in toks:
                    v = -int(t) if t[0] == 45 else int(t)
                    if v > limit or v < -limit:
                        big = 1
                        break
                if not big:
                    small.append(tuple(int(t) for t in toks))
            if progress and clauses % 2000000 == 0:
                info("  scan %s clauses%s (%.0fs)"
                     % (human(clauses), "", time.time() - t0))
    return dict(hdr=hdr, clauses_seen=clauses, xors=xors, units=units,
                small=small, lits=nlits, lenhist=lenhist)


def exactly_one_groups(small):
    """From small clauses, recover the exactly-one variable groups.

    A group of size L is recognised by the presence of the positive clause and
    of all L*(L-1)/2 negative binary clauses.  Returns list of (L, tuple(vars))
    sorted by first variable.
    """
    binset = set()
    pos = []
    for cl in small:
        if len(cl) == 2:
            a, b = cl
            if a < 0 and b < 0:
                x, y = -a, -b
                binset.add((x, y) if x < y else (y, x))
        elif len(cl) >= 4:
            if all(x > 0 for x in cl):
                pos.append(cl)
    out = []
    for cl in pos:
        L = len(cl)
        ok = True
        # pairwise
        for i in range(L):
            for j in range(i + 1, L):
                a, b = cl[i], cl[j]
                key = (a, b) if a < b else (b, a)
                if key not in binset:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            out.append((L, cl))
    out.sort(key=lambda p: p[1][0])
    return out


def detect_layout(scan):
    """Best-effort recovery of the encoder's variable blocks.

    The encoder (scripts/periodic_sat.py) allocates, in this order:
        W[0..P-1]                       -> vars 1..P                (the word)
        for i in 0..P: D[i][0..3]       -> 4 vars per phase         (heading)
        for i in 0..P: Z[i][*]          -> (2*ZMAX+1) vars per phase (z coord)
        for i in 0..P: U[i][*]          -> (UMAX-UMIN+1) per phase  (u coord)
        then auxiliary variables.
    Returns a dict (possibly partial) plus a list of human-readable notes.
    """
    hdr = scan["hdr"]
    notes = []
    lay = dict(P=None, nvars=hdr.nvars, D_start=None, Z_start=None,
               U_start=None, szD=None, szZ=None, szU=None, phases=None,
               free_start=None, word_var_hi=None)

    # --- P from an explicit "block the rotations of a word" clause: a clause
    # whose variable set is exactly {1..P} and whose length is P.
    for cl in scan["small"]:
        L = len(cl)
        if L < 8 or L > 300:
            continue
        vs = [abs(x) for x in cl]
        if len(set(vs)) == L and min(vs) == 1 and max(vs) == L:
            lay["P"] = L
            lay["word_var_hi"] = L
            notes.append("P=%d recovered from a length-%d clause over vars 1..%d" % (L, L, L))
            break

    # --- P from XOR lines: the first literal of each is -+W[i], i = 0..P-1
    if lay["P"] is None and scan["xors"]:
        hi = 0
        for x in scan["xors"]:
            if x:
                hi = max(hi, abs(x[0]))
        if hi >= 8:
            lay["P"] = hi
            lay["word_var_hi"] = hi
            notes.append("P=%d recovered from the first literal of the XOR lines" % hi)

    # --- one-hot groups give the phase blocks
    groups = exactly_one_groups(scan["small"])
    by_start = {}
    for L, cl in groups:
        by_start.setdefault(cl[0], (L, cl))
    szs = {}
    for L, cl in groups:
        szs.setdefault(L, []).append(cl)

    d_groups = szs.get(4, [])
    if d_groups:
        d_groups.sort(key=lambda cl: cl[0])
        lay["D_start"] = d_groups[0][0]
        lay["szD"] = 4
        lay["phases"] = len(d_groups)
        notes.append("heading groups: %d groups of 4, first at var %d"
                     % (len(d_groups), lay["D_start"]))
        if lay["P"] is None and lay["D_start"] > 5:
            lay["P"] = lay["D_start"] - 1
            lay["word_var_hi"] = lay["P"]
            notes.append("P=%d inferred from the first heading group" % lay["P"])

    # remaining group sizes (excluding the 4s) are the Z and U blocks
    others = sorted([(L, cl) for L, cl in groups if L != 4],
                    key=lambda p: p[1][0])
    if others:
        # contiguous runs of equal size, in variable order
        run = []
        cur = [others[0]]
        for L, cl in others[1:]:
            if L == cur[-1][0]:
                cur.append((L, cl))
            else:
                run.append(cur)
                cur = [(L, cl)]
        run.append(cur)
        if len(run) >= 2:
            zL = run[0][0][0]
            uL = run[1][0][0]
            lay["szZ"], lay["szU"] = zL, uL
            lay["Z_start"] = run[0][0][1][0]
            lay["U_start"] = run[1][0][1][0]
            notes.append("coordinate groups: Z size %d (first at %d), U size %d (first at %d)"
                         % (zL, lay["Z_start"], uL, lay["U_start"]))

    # --- heading free at phase 0/1?  (free-start emits 8 binary clauses, the
    #     pinned variant emits two unit clauses)
    if lay["D_start"] is not None:
        d0 = set(range(lay["D_start"], lay["D_start"] + 4))
        unit_vars = set(abs(u) for u in scan["units"])
        if lay["P"] is not None:
            dP = set(range(lay["D_start"] + 4 * lay["P"], lay["D_start"] + 4 * lay["P"] + 4))
        else:
            dP = set()
        if (d0 & unit_vars) or (dP & unit_vars):
            lay["free_start"] = False
            pinned = sorted((d0 | dP) & unit_vars)
            notes.append("heading is pinned by unit clauses (%s) -> not --free-start"
                         % pinned)
        else:
            lay["free_start"] = True
            notes.append("heading at phase 0 is free (--free-start style encoding)")

    if lay["szZ"] and lay["szZ"] % 2 == 1:
        lay["ZMAX"] = (lay["szZ"] - 1) // 2
    if lay["szU"]:
        lay["U_span"] = lay["szU"] - 1
    return lay, notes


# ----------------------------------------------------------------------------
# in-memory CNF + unit propagation (only needed for --order lookahead / --prune)
# ----------------------------------------------------------------------------


class MemCNF:
    """Flat array CNF with an occurrence CSR, and a trail-based propagator."""

    def __init__(self, path, expand_xor=False, progress=True, extra_clauses=None):
        self.path = path
        self.hdr = read_header(path)
        lits = array.array("i")
        off = array.array("i", [0])
        nv = self.hdr.nvars
        nxor = 0
        t0 = time.time()
        with open(path, "rb") as f:
            for line in f:
                if not line:
                    continue
                c = line[0]
                if c == 112 or c == 99:
                    continue
                if c == 120:
                    nxor += 1
                    if not expand_xor:
                        continue
                    toks = line[1:].split()
                    if toks and toks[-1] == b"0":
                        toks.pop()
                    xl = [int(t) for t in toks]
                    while len(xl) > 4:
                        nv += 1
                        for cl in parity_clauses(xl[:3] + [nv], 0):
                            lits.extend(cl)
                            off.append(len(lits))
                        xl = [nv] + xl[3:]
                    for cl in parity_clauses(xl, 1):
                        lits.extend(cl)
                        off.append(len(lits))
                    continue
                toks = line.split()
                if toks and toks[-1] == b"0":
                    toks.pop()
                if not toks:
                    continue
                lits.extend(b2i(t) for t in toks)
                off.append(len(lits))
                if progress and len(off) % 2000000 == 0:
                    info("  parse %s clauses (%.0fs)" % (human(len(off) - 1), time.time() - t0))
        if extra_clauses:
            # e.g. the symmetry-breaking clauses: they make the propagation
            # probes (and --prune-propagated) see the formula we will actually
            # solve.  Pruning stays sound either way: a cube refuted by a
            # *subset* of the clauses is refuted by all of them too.
            for cl in extra_clauses:
                lits.extend(cl)
                off.append(len(lits))
                m = max(cl) if max(cl) > -min(cl) else -min(cl)
                if abs(m) > nv:
                    nv = abs(m)
        self.nvars = nv
        self.lits = lits
        self.off = off
        self.nclauses = len(off) - 1
        self.nxor = nxor
        self._build_occ()

    def _build_occ(self):
        nv = self.nvars
        cnt = array.array("i", bytes(4 * (2 * nv + 2)))
        lits = self.lits
        off = self.off
        for cid in range(self.nclauses):
            for k in range(off[cid], off[cid + 1]):
                cnt[2 * (abs(lits[k]) - 1) + (0 if lits[k] > 0 else 1)] += 1
        start = array.array("i", bytes(4 * (2 * nv + 3)))
        s = 0
        for i in range(2 * nv + 2):
            start[i] = s
            s += cnt[i]
        start[2 * nv + 2] = s
        idx = array.array("i", bytes(4 * (s + 1)))
        fill = array.array("i", start[: 2 * nv + 3])
        for cid in range(self.nclauses):
            for k in range(off[cid], off[cid + 1]):
                l = lits[k]
                b = 2 * (abs(l) - 1) + (0 if l > 0 else 1)
                idx[fill[b]] = cid
                fill[b] += 1
        self.occ_start = start
        self.occ_idx = idx
        self.val = array.array("b", bytes(nv + 1))
        self.trail = []
        self.qpos = 0

    def reset(self):
        for lit in self.trail:
            self.val[abs(lit)] = 0
        del self.trail[:]
        self.qpos = 0

    def assign(self, lit):
        v = lit if lit > 0 else -lit
        s = 1 if lit > 0 else -1
        cur = self.val[v]
        if cur:
            return cur == s
        self.val[v] = s
        self.trail.append(lit)
        return True

    def propagate(self, budget=200000):
        """Returns (ok, n_implied, n_conflicts).  budget bounds clause visits."""
        val = self.val
        lits = self.lits
        off = self.off
        occ_start = self.occ_start
        occ_idx = self.occ_idx
        q = self.qpos
        n_impl = 0
        budget_hit = False
        while q < len(self.trail):
            lit = self.trail[q]
            q += 1
            neg = -lit
            b = 2 * (abs(neg) - 1) + (0 if neg > 0 else 1)
            for k in range(occ_start[b], occ_start[b + 1]):
                cid = occ_idx[k]
                unass = 0
                ulit = 0
                sat = False
                for j in range(off[cid], off[cid + 1]):
                    l = lits[j]
                    vl = val[l if l > 0 else -l]
                    if vl == 0:
                        unass += 1
                        ulit = l
                    elif (l > 0) == (vl > 0):
                        sat = True
                        break
                if sat:
                    continue
                budget -= 1
                if budget <= 0:
                    budget_hit = True
                    break
                if unass == 0:
                    return False, n_impl, 1
                if unass == 1:
                    if not self.assign(ulit):
                        return False, n_impl, 1
                    n_impl += 1
            if budget_hit:
                break
        self.qpos = q
        return True, n_impl, 0

    def closure(self, cube, budget=200000):
        """Propagate the cube from scratch.  Returns (ok, n_implied, assigned).

        `assigned` is the frozenset of variables fixed by the closure; the
        propagator keeps that assignment so that follow-up probes can be made
        *in the context of the node*, which is what makes cube selection
        meaningful.  Call reset() when done.
        """
        self.reset()
        for lit in cube:
            if not self.assign(lit):
                return False, 0, frozenset()
        ok, n, _ = self.propagate(budget)
        if not ok:
            return False, 0, frozenset()
        return True, n, frozenset(abs(l) for l in self.trail)

    def probe_in_context(self, lit, budget=200000):
        """Probe `lit` on top of the current (already propagated) assignment.

        Returns (ok, n_additional_implied).  Does not disturb the assignment:
        every literal added by the probe is undone before returning.
        """
        mark = len(self.trail)
        val = self.val
        if val[abs(lit)]:
            # already decided by the node closure
            return True, 0
        self.assign(lit)
        ok, _, _ = self.propagate(budget)
        n = len(self.trail) - mark
        while len(self.trail) > mark:
            l = self.trail.pop()
            val[abs(l)] = 0
        self.qpos = mark
        return ok, n

    def probe(self, lit, budget=200000):
        """Assume `lit`, propagate from scratch, return (ok, n_implied).

        Leaves the propagator in a clean state."""
        self.reset()
        self.assign(lit)
        ok, n, _ = self.propagate(budget)
        self.reset()
        return ok, n


def b2i(t):
    return -int(t[1:]) if t[0] == 45 else int(t)


def parity_clauses(lits, parity):
    out = []
    for m in range(1 << len(lits)):
        vals = [(m >> k) & 1 for k in range(len(lits))]
        if sum(vals) % 2 != parity:
            out.append([(-l if v else l) for l, v in zip(lits, vals)])
    return out


# ----------------------------------------------------------------------------
# variable pools ("decision variables" for the cube tree)
# ----------------------------------------------------------------------------


def parse_int_spec(spec, what):
    """'0-5', '3', '0,2,4', '1-3,7' -> sorted list of ints."""
    out = []
    for part in spec.split(","):
        part = part.strip()
        if not part:
            continue
        if "-" in part[1:]:
            a, b = part.split("-", 1) if not part.startswith("-") else (part[0], part[1:])
            a, b = int(a), int(b)
            if b < a:
                a, b = b, a
            out.extend(range(a, b + 1))
        else:
            out.append(int(part))
    if not out:
        die("empty %s spec %r" % (what, spec))
    return sorted(set(out))


def build_pool(spec, lay, hdr):
    """Resolve --vars into an ordered list of variable numbers.

    Grammar (comma separated items):
        word | w:IDXSPEC | all | aux | d:IDXSPEC | z:IDXSPEC | u:IDXSPEC |
        VARSPEC (raw variable numbers, e.g. 1-104)
    IDXSPEC / VARSPEC as in parse_int_spec.
    """
    pool = []
    P = lay.get("P")
    for part in spec.replace(";", ",").split(","):
        part = part.strip()
        if not part:
            continue
        key, _, arg = part.partition(":")
        key = key.strip().lower()
        if key in ("word", "w") and not arg:
            if not P:
                die("--vars word needs the word block size P; give it explicitly "
                    "(e.g. --vars 1-104) or use --layout-scan")
            pool.extend(range(1, P + 1))
        elif key == "w":
            idx = parse_int_spec(arg, "word index")
            if not P:
                die("--vars w:... needs P")
            bad = [i for i in idx if i < 0 or i >= P]
            if bad:
                die("word index %r out of range 0..%d" % (bad[0], P - 1))
            pool.extend(i + 1 for i in idx)
        elif key == "all":
            pool.extend(range(1, hdr.nvars + 1))
        elif key in ("d", "z", "u"):
            base = lay.get({"d": "D_start", "z": "Z_start", "u": "U_start"}[key])
            size = lay.get({"d": "szD", "z": "szZ", "u": "szU"}[key])
            if base is None or not size:
                die("--vars %s:... needs the %s block, which was not detected "
                    "(run `stats`; the encoder must be the periodic_sat.py family)"
                    % (key, key.upper()))
            phases = parse_int_spec(arg, "phase")
            for ph in phases:
                start = base + size * ph
                pool.extend(range(start, start + size))
        else:
            pool.extend(parse_int_spec(part, "variable"))
    if not pool:
        die("empty decision-variable pool")
    hi = max(pool)
    if hi > hdr.nvars:
        die("variable %d in --vars exceeds the CNF's %d variables" % (hi, hdr.nvars))
    return pool


# ----------------------------------------------------------------------------
# symmetry breaking: word rotations (necklace / lexicographically minimal word)
# ----------------------------------------------------------------------------


class ClauseSink:
    """Collects extra clauses / extra variables and can stream them out."""

    def __init__(self, nvars):
        self.nvars = nvars
        self.clauses = []

    def new_var(self):
        self.nvars += 1
        return self.nvars

    def add(self, cl):
        self.clauses.append(cl)

    def __len__(self):
        return len(self.clauses)


def add_min_rotation(sink, P):
    """Lexicographically minimal rotation of the word (w_0..w_{P-1} = vars 1..P).

    For every non-trivial rotation r = 1..P-1 we forbid  rot_r(w) < w, i.e. we
    assert  rot_r(w) <= w.  Written out, with a_i = w[(i+r) mod P] and b_i = w_i:

        rot_r(w) <= w   <=>
            for all i:  NOT ( EQ_{j<i}(a_j,b_j)  AND  a_i AND NOT b_i )

    where EQ_{j<i}(a_j,b_j) says "the first i positions of the rotation agree
    with the first i positions of w".  Auxiliary chain, one variable per i:

        p[r][0]     := TRUE                                  (unit clause)
        p[r][i+1]   <-> p[r][i] AND (a_i <-> b_i)            (6 clauses)

    and the P blocking clauses  [-p[r][i], -a_i, b_i].

    The chain must be a full equivalence, not just an implication: p[r][i] also
    occurs positively in a blocking clause, so a spuriously-TRUE p[r][i] would
    add clauses that are not implied by the intended constraint.

    This is a pure *restriction* of the solution set (it only removes candidate
    words), never an extension, so it can never turn UNSAT into SAT.  Removing
    solutions is harmless for UNSAT only under the rotation hypothesis of
    c2c_plan.md sec. 4; see there before trusting a verdict from this mode.
    """
    W = list(range(1, P + 1))
    aux_first = sink.nvars + 1
    ncl = 0
    for r in range(1, P):
        p = [None] * P
        for i in range(P):
            p[i] = sink.new_var()
        sink.add([p[0]])                       # p[r][0] is TRUE
        ncl += 1
        for i in range(P):
            a = W[(i + r) % P]
            b = W[i]
            sink.add([-p[i], -a, b])           # p[i] AND a AND NOT b is forbidden
            ncl += 1
            if i + 1 < P:
                pp, pn = p[i], p[i + 1]
                sink.add([-pp, -a, -b, pn])    # p AND  a AND  b -> p'
                sink.add([-pp, a, b, pn])      # p AND ~a AND ~b -> p'
                sink.add([-pn, pp])            # p' -> p
                sink.add([-pn, -a, b])         # p' -> (a -> b)
                sink.add([-pn, a, -b])         # p' -> (b -> a)
                ncl += 5
    return dict(mode="min-rot", clauses=ncl, aux_vars=sink.nvars - aux_first + 1,
                aux_first=aux_first)


# ----------------------------------------------------------------------------
# the split tree
# ----------------------------------------------------------------------------


class Node:
    __slots__ = ("nid", "parent", "depth", "lit", "used", "child", "forced")

    def __init__(self, nid, parent, depth, lit):
        self.nid = nid
        self.parent = parent
        self.depth = depth
        self.lit = lit          # literal added relative to the parent, or None
        self.used = None        # frozenset of variables on the path
        self.child = None       # (left_id, right_id) once split
        self.forced = ()        # literals forced at this node by probing


def build_tree(pool, ncubes, order="prefix", rng=None, prober=None,
               lookahead_pool=16, lookahead_budget=200000,
               lookahead_seconds=30.0):
    """Split the frontier until there are `ncubes` leaves.

    Invariant at all times: the frontier is a set of pairwise disjoint cubes
    whose disjunction is the tautology (a "cut" of a binary decision tree).
    Each step replaces one leaf C by (C AND v), (C AND ~v).

    With a propagator available the split is propagation aware:

      * a leaf whose cube is already refuted by unit propagation is not split;
        it becomes a pruned leaf (it is UNSAT, so it contributes no models);
      * candidates that the leaf's own closure already fixes are skipped, so
        no frontier slot is spent on a variable that is not free at that node;
      * if exactly one of +v / -v is refuted *at that node*, v is a failed
        literal: the surviving sign is appended to the leaf's forced literals
        and the leaf is re-queued, without growing the frontier.  Splitting
        there would create one dead child and one child covering the parent's
        entire space, i.e. no progress.

    Returns (nodes, leaves, refuted_ids).
    """
    if ncubes < 1:
        die("--cubes must be >= 1")
    nodes = []
    root = Node(0, -1, 0, None)
    root.used = frozenset()
    nodes.append(root)
    # Split the SHALLOWEST (i.e. the largest: a depth-d cube covers 2^-d of the
    # space) leaf next.  That is what makes the N leaves comparable in size,
    # which is what a parallel work queue needs.  Splitting the deepest leaf
    # instead builds a chain: one depth-63 cube covering 2^-63 of the space
    # next to a depth-1 cube covering half of it.
    heap = [(0, 0)]                 # (depth, id): largest volume first
    leaves = {0: root}
    refuted = set()
    counter = 1

    poolord = list(pool)
    if order == "random":
        (rng or random.Random(0)).shuffle(poolord)
    elif order == "bitrev":
        n = len(poolord)
        k = max(1, (n - 1).bit_length())

        def _rev(i):
            return int(format(i, "0%db" % k)[::-1], 2)

        poolord = [v for _, v in sorted((_rev(i), v) for i, v in enumerate(poolord))]

    # Count only LIVE leaves against the target: a refuted leaf is not a job,
    # so asking for 16 cubes must yield 16 real jobs, not 16 minus the freebies
    # that unit propagation already settled.
    while len(leaves) - len(refuted) < ncubes:
        if not heap:
            warn("decision-variable pool exhausted before reaching %d live "
                 "cubes; using %d live (%d refuted) leaves"
                 % (ncubes, len(leaves) - len(refuted), len(refuted)))
            break
        _, nid = heapq.heappop(heap)
        leaf = leaves.pop(nid)
        cands = [v for v in poolord if v not in leaf.used]
        if not cands:
            leaves[nid] = leaf
            continue

        if prober is None:
            v = cands[0]
            okn = okp = True
        else:
            cube = leaf_cube(nodes, leaf)
            # ONE propagation closure per node; the candidate probes below run
            # on top of it and undo themselves, so it is reused, not redone
            ok, _, assigned = prober.closure(cube, lookahead_budget)
            if not ok:
                prober.reset()
                refuted.add(nid)            # dead by propagation
                leaves[nid] = leaf
                continue
            cands = [x for x in cands if x not in assigned]
            if not cands:
                prober.reset()
                leaves[nid] = leaf
                continue
            if order == "lookahead":
                deadline = (time.time() + lookahead_seconds
                            if lookahead_seconds and lookahead_seconds > 0
                            else None)
                v, _why, okn, okp = choose_lookahead(cands, prober,
                                                     lookahead_pool,
                                                     lookahead_budget,
                                                     deadline)
            else:
                v = cands[0]
                okn = okp = True            # cheap order: no probing
            prober.reset()
            if not okn and okp:
                leaf.forced = leaf.forced + (v,)
                leaf.used = leaf.used | {v}
                leaves[nid] = leaf
                heapq.heappush(heap, (leaf.depth, nid))
                continue
            if okn and not okp:
                leaf.forced = leaf.forced + (-v,)
                leaf.used = leaf.used | {v}
                leaves[nid] = leaf
                heapq.heappush(heap, (leaf.depth, nid))
                continue
            if not okn and not okp:
                refuted.add(nid)            # both sides dead
                leaves[nid] = leaf
                continue

        left = Node(counter, nid, leaf.depth + 1, -v)
        counter += 1
        right = Node(counter, nid, leaf.depth + 1, v)
        counter += 1
        leaf.child = (left.nid, right.nid)
        base_used = leaf.used | {v}
        for ch in (left, right):
            ch.used = base_used
            ch.forced = leaf.forced
        nodes.append(left)
        nodes.append(right)
        leaves[left.nid] = left
        leaves[right.nid] = right
        heapq.heappush(heap, (left.depth, left.nid))
        heapq.heappush(heap, (right.depth, right.nid))

    return nodes, sorted(leaves.values(), key=lambda n: n.nid), refuted


def choose_lookahead(cands, prober, k, budget, deadline):
    """March-style lookahead, probing *in the context of the node*.

    Precondition: `prober` currently holds the UNIT-PROPAGATION CLOSURE of the
    node's cube (the caller computed it once; recomputing it per candidate made
    a 16-cube split of the 6.5M-clause p104 instance run for over half an hour).
    probe_in_context() restores the assignment after each trial, so the closure
    stays valid for the next candidate.

    Score for candidate v, from the two branch probes (-v gives n-, +v gives n+):

        both sides refuted       -> node is dead              10^12
        exactly one side refuted  -> v is a failed literal    10^9 + min
        otherwise                -> min(n-,n+) then n-+n+, i.e. a *balanced*
                                    split (the harder branch should stay as
                                    hard as possible so the queue stays even)

    Probing relative to the empty assignment -- the obvious implementation --
    keeps proposing variables that the node already fixes, producing vacuous
    cubes (one side dead, the other side unconstrained).  Measurement in
    c2c_plan.md sec. 6.

    Returns (var, reason, ok_pos, ok_neg).
    """
    if len(cands) > k:
        step = max(1, len(cands) // k)
        sample = cands[::step][:k]
    else:
        sample = cands
    best = None
    for v in sample:
        if deadline is not None and time.time() > deadline:
            break
        okn, nn = prober.probe_in_context(-v, budget)
        okp, np_ = prober.probe_in_context(v, budget)
        if not okn and not okp:
            score = 10 ** 12
        elif not okn or not okp:
            score = 10 ** 9 + min(nn, np_)
        else:
            score = min(nn, np_) * 1000 + (nn + np_)
        key = (score, -v)
        if best is None or key > best[0]:
            best = (key, v, okn, okp, nn, np_)
    if best is None:
        return cands[0], "deadline", True, True
    _key, v, okn, okp, nn, np_ = best
    return v, "lookahead(min=%d,sum=%d)" % (min(nn, np_), nn + np_), okn, okp


def leaf_cube(nodes, leaf):
    """Cube of a leaf: split literals along its path, then the literals that
    failed-literal probing forced at that node.

    A forced literal is *implied* by the path literals (that is what the probe
    proved), so appending it changes no truth value: the disjunction of the
    cubes stays a tautology, the cubes just get sharper.
    """
    lits = []
    n = leaf
    while n is not None and n.lit is not None:
        lits.append(n.lit)
        n = nodes[n.parent]
    lits.reverse()
    lits.extend(leaf.forced)
    return lits


def cube_str(lits):
    return " ".join(map(str, lits))


# ----------------------------------------------------------------------------
# emitters
# ----------------------------------------------------------------------------

SOLVER_HINTS = {
    "kissat": "kissat --quiet {cnf}",
    "cadical": "cadical -q {cnf}",
    "paraFROST": "paraFROST {cnf}",
}


def write_cube_cnf(base_blob, base_extra_lines, out_path, nvars, nclauses, cube):
    """p-line + extra clauses (symbreak) + base body + cube unit clauses."""
    with open(out_path, "wb") as f:
        f.write(b"p cnf %d %d\n" % (nvars, nclauses))
        if base_extra_lines:
            f.write(base_extra_lines)
        f.write(base_blob)
        if base_blob and not base_blob.endswith(b"\n"):
            f.write(b"\n")
        for lit in cube:
            f.write(b"%d 0\n" % lit)


def blob_of(path, xor_expand=False):
    """Return dict(blob, n_clauses, n_xor, nvars) for the base CNF body.

    The 'p' line is dropped (it is rewritten by the caller with the corrected
    counts).  With xor_expand the 'x' lines are turned into plain clauses that
    are appended to the blob, so the result is a genuine plain CNF readable by
    Kissat / CaDiCaL; fresh variables are allocated above the header's count.
    """
    hdr = read_header(path)
    with open(path, "rb") as f:
        body = f.read()
    nl = body.find(b"\n")
    if body[:nl].lstrip()[:1] == b"p":
        body = body[nl + 1:]
    nxor = body.count(b"\nx") + (1 if body[:1] == b"x" else 0)
    if not xor_expand:
        return dict(blob=body, n_clauses=hdr.nclauses, n_xor=nxor,
                    nvars=hdr.nvars, expanded=False)
    out = []
    add = []
    nv = hdr.nvars
    pos = 0
    n = len(body)
    ncl = 0
    while pos < n:
        nl = body.find(b"\n", pos)
        if nl < 0:
            nl = n
        line = body[pos:nl]
        pos = nl + 1
        if not line:
            continue
        c = line[0]
        if c == 99:  # 'c'
            out.append(line + b"\n")
            continue
        if c == 120:  # 'x'
            toks = line[1:].split()
            if toks and toks[-1] == b"0":
                toks.pop()
            xl = [b2i(t) for t in toks]
            while len(xl) > 4:
                nv += 1
                for cl in parity_clauses(xl[:3] + [nv], 0):
                    add.append(cl)
                    ncl += 1
                xl = [nv] + xl[3:]
            for cl in parity_clauses(xl, 1):
                add.append(cl)
                ncl += 1
            continue
        ncl += 1
        out.append(line + b"\n")
    buf = "".join(" ".join(map(str, cl)) + " 0\n" for cl in add).encode()
    return dict(blob=b"".join(out) + buf, n_clauses=ncl, n_xor=nxor,
                nvars=nv, expanded=True)


# ----------------------------------------------------------------------------
# subcommands
# ----------------------------------------------------------------------------


def cmd_stats(args):
    hdr = read_header(args.base)
    print("file            %s" % args.base)
    print("size            %s bytes" % human(os.path.getsize(args.base)))
    print("header          p cnf %d %d" % (hdr.nvars, hdr.nclauses))
    scan = scan_cnf(args.base, keep_small=True)
    print("clauses read    %d" % scan["clauses_seen"])
    print("literals        %d (avg %.2f/clause)"
          % (scan["lits"], scan["lits"] / max(1, scan["clauses_seen"])))
    print("XOR lines       %d %s" % (len(scan["xors"]),
                                     "(CryptoMiniSat/ParaFROST format; NOT plain)"
                                     if scan["xors"] else "(plain CNF)"))
    print("unit clauses    %d" % len(scan["units"]))
    hist = sorted(scan["lenhist"].items())
    print("length hist     %s%s" % (hist[:14], " ..." if len(hist) > 14 else ""))
    lay, notes = detect_layout(scan)
    print("layout:")
    for k in ("P", "D_start", "szD", "Z_start", "szZ", "ZMAX", "U_start", "szU",
              "U_span", "free_start", "phases"):
        if lay.get(k) is not None:
            print("  %-10s %s" % (k, lay[k]))
    for n in notes:
        print("  - %s" % n)
    if lay.get("P"):
        print("suggested split:  --vars word            (%d word bits)" % lay["P"])
        if lay.get("D_start"):
            print("                  --vars d:1-%d           (heading trajectory bits)"
                  % min(6, lay["P"]))
    return 0


def cmd_split(args):
    t0 = time.time()
    base = args.base
    hdr = read_header(base)
    outdir = args.out_dir
    os.makedirs(outdir, exist_ok=True)

    info("base %s  (%d vars, %d clauses)" % (base, hdr.nvars, hdr.nclauses))

    # ---- layout ------------------------------------------------------------
    need_layout = args.vars in ("auto", "word") or ":" in args.vars \
        or args.symbreak == "min-rot"
    scan = None
    lay = dict(P=None)
    if need_layout:
        info("scanning %s for structural layout ..." % base)
        scan = scan_cnf(base)
        lay, notes = detect_layout(scan)
        for n in notes:
            info("  layout: %s" % n)
        if scan["xors"] and not args.expand_xor and not args.keep_xor:
            warn("%d XOR ('x') lines found: this file is NOT a plain CNF. "
                 "Kissat/CaDiCaL cannot read it.  Use --expand-xor (sound, adds "
                 "auxiliary variables) or --keep-xor with an XOR-capable solver "
                 "(ParaFROST/CryptoMiniSat)." % len(scan["xors"]))
    if args.vars == "auto":
        if lay.get("P"):
            args.vars = "word"
        else:
            die("could not detect the word block; pass --vars explicitly "
                "(e.g. --vars 1-104)")
    pool = build_pool(args.vars, lay, hdr)

    # ---- base body (needed first: it fixes the aux-variable namespace) ------
    info("loading base body ...")
    bd = blob_of(base, xor_expand=args.expand_xor)
    blob = bd["blob"]
    n_base_clauses = bd["n_clauses"]
    n_xor = bd["n_xor"]

    # ---- symmetry breaking -------------------------------------------------
    # NOTE the aux variables of the symmetry breaker are allocated ABOVE the
    # variables that --expand-xor introduced, otherwise the two namespaces
    # collide (silent corruption of both).
    sym = args.symbreak
    sink = ClauseSink(bd["nvars"])
    sym_stats = dict(mode=sym, clauses=0, aux_vars=0, conditional=False, obligation="")
    if sym == "min-rot":
        P = lay.get("P")
        if not P:
            die("--symbreak min-rot needs the word block size P (detect it with "
                "`stats`, or pass --phases/--P)" )
        sym_stats = add_min_rotation(sink, P)
        sym_stats["mode"] = "min-rot"
        sym_stats["conditional"] = True
        zmax = lay.get("ZMAX")
        uspan = lay.get("U_span")
        sym_stats["obligation"] = (
            "min-rot preserves SAT/UNSAT iff every solution word w of the *bounded* "
            "encoding has a rotation that is also a solution of the same bounded "
            "encoding.  Sufficient condition (see c2c_plan.md sec.4): the solution "
            "trajectory satisfies span_z <= %s and span_u <= min(UMAX, -UMIN).  "
            "Detected box: Z has %s values (ZMAX=%s), U has %s values (span %s)."
            % (zmax, lay.get("szZ"), zmax, lay.get("szU"), uspan))

    # ---- variable pool order / lookahead -----------------------------------
    rng = random.Random(args.seed)
    prober = None
    if args.order == "lookahead" or args.prune_propagated:
        info("parsing %s into memory for propagation ..." % base)
        prober = MemCNF(base, expand_xor=args.expand_xor,
                        extra_clauses=sink.clauses)
        info("  %d clauses, %d vars (%.0fs)"
             % (prober.nclauses, prober.nvars, time.time() - t0))

    nodes, leaves, refuted = build_tree(
        pool, args.cubes, order=args.order, rng=rng, prober=prober,
        lookahead_pool=args.lookahead_pool,
        lookahead_budget=args.lookahead_budget,
        lookahead_seconds=args.lookahead_seconds)
    cubes = [leaf_cube(nodes, lf) for lf in leaves]
    depths = [len(c) for c in cubes]
    info("split tree: %d internal nodes, %d leaves, cube length %d..%d, "
         "max split depth %d%s"
         % (len(nodes) - len(leaves), len(leaves), min(depths), max(depths),
            max(lf.depth for lf in leaves),
            (", %d refuted during construction" % len(refuted)) if refuted else ""))

    # ---- optional propagation pruning --------------------------------------
    # A cube whose conjunction with the base is refuted by UNIT PROPAGATION is
    # UNSAT, so it carries no model and may be dropped from the work list.  We
    # keep it in the manifest (flagged) so that the tree still matches the
    # certificate, and write its .res file so `status` counts it as UNSAT.
    # Nodes that the builder itself refuted sit at leaf ids; map them to the
    # cube index they ended up at.
    pruned = set()
    if refuted:
        leaf_ids = [lf.nid for lf in leaves]
        for nid in refuted:
            if nid in leaf_ids:
                pruned.add(leaf_ids.index(nid))
    if args.prune_propagated and prober is not None:
        for i, cu in enumerate(cubes):
            ok = True
            for lit in cu:
                if not prober.assign(lit):
                    ok = False
                    break
            if ok:
                ok, _, _ = prober.propagate(args.lookahead_budget)
            prober.reset()
            if not ok:
                pruned.add(i)
        info("cubes refuted by unit propagation (dropped): %d of %d"
             % (len(pruned), len(cubes)))

    # ---- base body already loaded above ------------------------------------
    if bd["expanded"]:
        info("  XOR lines expanded: %d -> plain clauses (vars %d -> %d)"
             % (n_xor, hdr.nvars, bd["nvars"]))

    extra_bytes = b""
    if sink.clauses:
        extra_bytes = "".join(" ".join(map(str, cl)) + " 0\n"
                              for cl in sink.clauses).encode()

    nvars_final = max(hdr.nvars, sink.nvars)
    ncl_final = n_base_clauses + len(sink.clauses)

    # ---- emit cubes ---------------------------------------------------------
    fmt = args.format
    width = max(3, len(str(len(cubes) - 1)))
    manifest_cubes = []
    info("writing %d cube files (format=%s) ..." % (len(cubes), fmt))
    for i, cu in enumerate(cubes):
        name = "cube_%0*d" % (width, i)
        rec = dict(id=i, name=name, cube=[[abs(l), 1 if l > 0 else -1] for l in cu])
        is_pruned = i in pruned
        rec["pruned"] = "unit-propagation" if is_pruned else False
        if fmt == "full" and not is_pruned:
            cnf = os.path.join(outdir, name + ".cnf")
            write_cube_cnf(blob, extra_bytes, cnf, nvars_final,
                           ncl_final + len(cu), cu)
            rec["cnf"] = os.path.basename(cnf)
            rec["bytes"] = os.path.getsize(cnf)
        cube_file = os.path.join(outdir, name + ".cube")
        with open(cube_file, "w", newline="\n") as f:
            f.write(cube_str(cu) + (" " if cu else "") + "0\n")
        rec["cube_file"] = os.path.basename(cube_file)
        if is_pruned:
            # record the refutation here, so that status and run_parallel need
            # no special case: a pruned cube simply already has its .res file
            with open(os.path.join(outdir, name + ".res"), "w", newline="\n") as f:
                f.write("%s s UNSATISFIABLE (unit propagation) 0s\n" % name)
        manifest_cubes.append(rec)
        if (i + 1) % 16 == 0 or i + 1 == len(cubes):
            info("  %d/%d" % (i + 1, len(cubes)))

    # ---- manifest -----------------------------------------------------------
    manifest = dict(
        tool="%s %s" % (PROG, VERSION),
        created=time.strftime("%Y-%m-%dT%H:%M:%S"),
        base=os.path.abspath(base),
        base_nvars=hdr.nvars,
        base_nclauses=hdr.nclauses,
        base_xor_lines=n_xor,
        xor_expanded=bool(args.expand_xor),
        out_nvars=nvars_final,
        out_nclauses=ncl_final,
        layout={k: v for k, v in lay.items() if v is not None},
        vars_spec=args.vars,
        vars_pool=pool,
        order=args.order,
        seed=args.seed,
        symbreak=sym_stats,
        conditional=bool(sym_stats.get("conditional")),
        format=fmt,
        pruned_cubes=sorted(pruned),
        ncubes=len(cubes),
        tree=dict(
            nodes=[dict(id=n.nid, parent=n.parent, lit=n.lit,
                        forced=list(n.forced),
                        children=list(n.child) if n.child else None)
                   for n in nodes],
            leaves=[lf.nid for lf in leaves],
        ),
        cubes=manifest_cubes,
        soundness=dict(
            exhaustiveness="unconditional (binary-split frontier is a partition); "
                           "verify with `c2c_split.py cover --dir`",
            symmetry="conditional" if sym_stats.get("conditional") else "none used",
        ),
    )
    with open(os.path.join(outdir, "manifest.json"), "w", newline="\n") as f:
        json.dump(manifest, f, indent=1)

    with open(os.path.join(outdir, "cubes.txt"), "w", newline="\n") as f:
        for cu in cubes:
            f.write(cube_str(cu) + (" " if cu else "") + "0\n")

    write_runner(outdir, manifest, args)

    # ---- coverage certificate ---------------------------------------------
    cert = coverage_certificate(nodes, leaves, cubes, sym_stats, sorted(pruned), lay)
    with open(os.path.join(outdir, "coverage.txt"), "w", newline="\n") as f:
        f.write(cert)

    info("done in %.0fs -> %s" % (time.time() - t0, outdir))
    if sym_stats.get("conditional"):
        warn("SYMMETRY BREAKING IS CONDITIONAL -- see %s/coverage.txt sec. 4"
             % outdir)
    print("%d cubes, %d clauses each (%s), out-dir %s"
          % (len(cubes), ncl_final + max((len(c) for c in cubes), default=0),
             human(os.path.getsize(base)), outdir))
    return 0


RUNNER_TEMPLATE = """#!/bin/bash
# run_parallel.sh -- generated by c2c_split.py __VERSION__
#
# Runs every cube of this split, $JOBS at a time, with a *dynamic* work queue:
# no static core->cube assignment, because cube hardness varies by orders of
# magnitude, so whichever core finishes first takes the next cube.
# Restart safe: a cube whose .res file exists is skipped, so re-running after a
# crash, a reboot or a timeout resumes where it stopped.
#
#   JOBS=16 ./run_parallel.sh                             # default from split
#   SOLVER_CMD='kissat --quiet $cnf' ./run_parallel.sh    # override solver
#   TIMEOUT=86400 JOBS=16 ./run_parallel.sh               # 24 h cap per cube
#   ./run_parallel.sh > run.log 2>&1 &                    # detach
#
# Afterwards:  python3 c2c_split.py status --dir .

set -u
DIR=$(cd "$(dirname "$0")" && pwd)
JOBS=${JOBS:-__JOBS__}
SOLVER_CMD=${SOLVER_CMD:-'__SOLVERCMD__'}
TIMEOUT=${TIMEOUT:-0}
PYTHON=${PYTHON:-python3}

run_one() {
  local c="$1"
  local cnf base t0 t1 r el
  base="${c%.cnf}"
  base="${base%.cube}"
  cnf="$base.cnf"
  export cnf
  [ -f "$base.res" ] && return 0
__PREPARE__  t0=$(date +%s)
  if [ "$TIMEOUT" != "0" ]; then
    timeout "$TIMEOUT" bash -c "$SOLVER_CMD" > "$base.out" 2>&1
  else
    bash -c "$SOLVER_CMD" > "$base.out" 2>&1
  fi
  t1=$(date +%s); el=$((t1-t0))
  r=$(grep -m1 '^s ' "$base.out" 2>/dev/null | tr -s ' ')
  [ -z "$r" ] && r="s UNKNOWN"
  printf '%s %s %ss\n' "$(basename "$base")" "$r" "$el" > "$base.res"
  echo "$(date '+%F %T') $(basename "$base") $r ${el}s"
}
export -f run_one
export SOLVER_CMD TIMEOUT

CUBES=$(ls "$DIR"/__GLOB__ 2>/dev/null | sort)
N=$(printf '%s\n' "$CUBES" | grep -c . )
echo "== $DIR: $N cubes, $JOBS parallel, solver: $SOLVER_CMD =="
start=$(date +%s)
printf '%s\n' "$CUBES" | xargs -r -P "$JOBS" -I{} bash -c 'run_one "$@"' _ {}
echo "== wall $(($(date +%s)-start))s =="
echo "== verdict =="
$PYTHON "$DIR/c2c_split.py" status --dir "$DIR" || true
"""


def write_runner(outdir, manifest, args):
    """Emit run_parallel.sh: dynamic N-way scheduling with restart safety."""
    solver = args.solver
    tmpl = SOLVER_HINTS.get(solver)
    if tmpl is None:
        if "{cnf}" not in solver:
            die("--solver must be kissat|cadical|paraFROST or a command "
                "template containing {cnf}")
        tmpl = solver
    solvercmd = tmpl.replace("{cnf}", "$cnf")
    if manifest["format"] == "full":
        glob = "cube_*.cnf"
        prepare = ""
    else:
        glob = "cube_*.cube"
        prepare = (
            '  if [ ! -f "$cnf" ]; then\n'
            '    $PYTHON "$DIR/c2c_split.py" apply --base "%s" --cube "$c" '
            '--out "$cnf" %s || return 1\n'
            '  fi\n') % (manifest["base"],
                         "--expand-xor" if manifest.get("xor_expanded") else "")
    sh = (RUNNER_TEMPLATE
          .replace("__VERSION__", "%s %s" % (PROG, VERSION))
          .replace("__JOBS__", str(args.jobs))
          .replace("__SOLVERCMD__", solvercmd)
          .replace("__GLOB__", glob)
          .replace("__PREPARE__", prepare))
    path = os.path.join(outdir, "run_parallel.sh")
    with open(path, "w", newline="\n") as f:
        f.write(sh)
    try:
        os.chmod(path, 0o755)
    except OSError:
        pass
    # a copy of this script, so the out-dir is self-contained on the far side
    me = os.path.abspath(__file__)
    dst = os.path.join(outdir, "c2c_split.py")
    if os.path.abspath(dst) != me:
        try:
            with open(me, "rb") as s, open(dst, "wb") as d:
                d.write(s.read())
        except OSError:
            pass


def coverage_certificate(nodes, leaves, cubes, sym=None, pruned=(), layout=None):
    """Human- and machine-checkable exhaustiveness argument for the split."""
    byid = {n.nid: n for n in nodes}
    nint = sum(1 for n in nodes if n.child)
    lines = []
    A = lines.append
    A("CUBE-AND-CONQUER COVERAGE CERTIFICATE")
    A("generated by c2c_split.py %s" % VERSION)
    A("")
    A("1. THE CLAIM")
    A("   Let F be the base CNF (with any extra clauses listed in manifest.json),")
    A("   and let c_1..c_N be the cubes below.  Then")
    A("")
    A("        F  ==  OR_{i=1..N} (F AND c_i)                              (EQ)")
    A("")
    A("   Consequences: if some (F AND c_i) is SAT then F is SAT; if every")
    A("   (F AND c_i) is UNSAT then F is UNSAT.  Nothing else is used.")
    A("")
    A("2. THE STRUCTURE")
    A("   The cubes are the leaves of a binary decision tree:")
    A("     - the root has the empty cube (no literals);")
    A("     - every internal node is split on ONE variable v into the two")
    A("       children  C AND v  and  C AND ~v, where C is the node's cube;")
    A("     - the cubes are exactly the leaves of that tree.")
    A("   %d internal nodes and %d leaves satisfy  #leaves = #internal + 1," % (nint, len(leaves)))
    A("   which is the counting identity for a binary tree cut.")
    A("")
    A("3. THE PROOF OF (EQ)")
    A("   For every node cube C and its split variable v,")
    A("        C  ==  (C AND v) OR (C AND ~v)          [since v OR ~v is a tautology]")
    A("   Applying this at the root and then recursively at every internal node")
    A("   until only leaves remain turns the tautology 'true' into the disjunction")
    A("   of all leaf cubes.  Hence  true == OR_i c_i,  and conjoining with F")
    A("   (which distributes over disjunction) gives (EQ).                  [QED]")
    A("")
    A("   Two side conditions make this a *partition*, which is what lets us")
    A("   assign cubes to cores without double counting:")
    A("     (a) disjointness: two leaves differ on some split variable, so no")
    A("         assignment satisfies both cubes;")
    A("     (b) consistency: along every root-to-leaf path no variable is split")
    A("         twice, so no cube contains both v and ~v.")
    A("   Both are checked below, from the tree itself, not from the cubes.")
    A("")
    # ---- check (a) and (b) ----
    problems = []
    for lf in leaves:
        seen = set()
        n = byid[lf.nid]
        while n is not None and n.lit is not None:
            v = abs(n.lit)
            if v in seen:
                problems.append("leaf %d splits variable %d twice"
                                % (lf.nid, v))
            seen.add(v)
            n = byid[n.parent] if n.parent != -1 else None
        # `forced` is inherited down the tree, so only the leaf's own tuple
        # lists every forced literal of this cube exactly once
        for lit in (getattr(lf, "forced", ()) or ()):
            if abs(lit) in seen:
                problems.append("leaf %d: forced literal %d collides with its "
                                "path" % (lf.nid, lit))
            seen.add(abs(lit))
    for n in nodes:
        if n.child:
            l = byid[n.child[0]]
            r = byid[n.child[1]]
            if l.parent != n.nid or r.parent != n.nid:
                problems.append("node %d has badly linked children" % n.nid)
            if abs(l.lit) != abs(r.lit) or l.lit != -r.lit:
                problems.append("node %d children are not (v, ~v) of one variable" % n.nid)
        else:
            if n.nid not in [lf.nid for lf in leaves]:
                problems.append("internal node %d has no children" % n.nid)
    A("   CHECK (a) consistency: %s" % ("OK" if not problems else "FAILED"))
    A("   CHECK (b) tree well-formed: %s" % ("OK" if not problems else "FAILED"))
    for p in problems:
        A("       !! %s" % p)
    A("")
    mode = (sym or {}).get("mode", "none")
    A("4. PRUNED CUBES (sound omission)")
    if pruned:
        A("   %d cube(s) were refuted by UNIT PROPAGATION at split time and carry" % len(pruned))
        A("   no clause files: %s" % ", ".join(str(i) for i in pruned))
        A("   This is sound, but note it is a *different* argument than (EQ):")
        A("   for such a cube we know F AND c_i |-_UP  FALSE, i.e. (F AND c_i) is")
        A("   UNSAT, so deleting it from the disjunction in (EQ) preserves models:")
        A("        OR_{kept} (F AND c_i)  ==  F,     because F AND c_i == FALSE.")
        A("   The empty-clause derivation is exactly the run of unit propagation,")
        A("   reproducible with `c2c_split.py split ... --prune-propagated`.")
    else:
        A("   None: every leaf of the tree is a real job.")
    A("")
    A("5. THE ONE CONDITIONAL COMPONENT")
    A("   Exhaustiveness above is unconditional.  Whether a verdict transfers to")
    A("   the *intended* mathematical question depends only on the extra clauses")
    A("   recorded in manifest.json under `symbreak`:")
    A("")
    if mode == "min-rot":
        P = (layout or {}).get("P")
        zmax = (layout or {}).get("ZMAX")
        szu = (layout or {}).get("szU")
        A("     symbreak = min-rot  (ACTIVE, %s clauses, %s aux vars)"
          % ((sym or {}).get("clauses"), (sym or {}).get("aux_vars")))
        A("       Extra clauses: for every r in 1..P-1 (P = %s) and every i in 0..P-1," % P)
        A("            p[r][i] AND w[(i+r) mod P] AND NOT w[i]     is forbidden")
        A("       with p[r][0] = TRUE and p[r][i+1] <-> p[r][i] AND (w[(i+r) mod P] <-> w[i]).")
        A("       Semantics: rot_r(w) <= w for all r, i.e. w is the lexicographically")
        A("       least rotation of its rotation class (a necklace representative).")
        A("")
        A("       SOUNDNESS OBLIGATION (not checkable from the CNF alone):")
        A("       the SAT/UNSAT status is unchanged iff every solution word w of the")
        A("       encoding has SOME rotation that is also a solution of the SAME")
        A("       bounded encoding.  min-rot only *removes* candidates, so a SAT")
        A("       verdict is always safe (check the witness in the base CNF); an")
        A("       UNSAT verdict is conditional on this obligation.")
        A("")
        A("       Why it can fail: the encoding pins the phase-0 position to the")
        A("       origin inside a bounded box (detected: Z has %s values ZMAX=%s," % (None, zmax))
        A("       U has %s values), and a word rotation moves the phase anchor, so" % szu)
        A("       the rotated trajectory is the same cell set *re-anchored*, which")
        A("       need not fit the same box.  A sufficient condition is")
        A("            span_z(solution) <= ZMAX   and   span_u(solution) <= min(UMAX, -UMIN),")
        A("       i.e. the trajectory never uses the full width of the box; see")
        A("       c2c_plan.md sec. 4 for the derivation and the recommended posture.")
        A("")
        A("       DEFAULT POSTURE: rerun without --symbreak for the result you report.")
    else:
        A("     symbreak = none  ->  nothing was added.  The verdict is exactly a")
        A("       verdict about the encoded CNF: no hypothesis, nothing to verify")
        A("       beyond the cubes themselves.")
    A("")
    A("6. THE CUBES")
    A("   %d leaves" % len(cubes))
    for i, cu in enumerate(cubes):
        mark = "  [pruned by propagation]" if i in pruned else ""
        A("     %4d  depth %2d  %s%s"
          % (i, len(cu), cube_str(cu) if cu else "(empty)", mark))
    return "\n".join(lines) + "\n"


    A("5. THE CUBES")
    A("   %d leaves" % len(cubes))
    for i, cu in enumerate(cubes):
        A("     %4d  depth %2d  %s" % (i, len(cu), cube_str(cu) if cu else "(empty)"))
    return "\n".join(lines) + "\n"


def cmd_cover(args):
    d = args.dir
    man = load_manifest(d)
    nodes = [Node(n["id"], n["parent"], 0, n["lit"]) for n in man["tree"]["nodes"]]
    for n, m in zip(nodes, man["tree"]["nodes"]):
        n.child = tuple(m["children"]) if m["children"] else None
        n.forced = tuple(m.get("forced") or ())
    byid = {n.nid: n for n in nodes}
    # recompute depth/used and cubes from the tree, then compare with the manifest
    for n in nodes:
        n.depth = 0
        p = n.parent
        while p != -1:
            n.depth += 1
            p = byid[p].parent
    leaves = [byid[i] for i in man["tree"]["leaves"]]
    cubes = [leaf_cube(nodes, lf) for lf in leaves]
    ok = True
    if len(cubes) != man["ncubes"]:
        warn("manifest ncubes=%d but tree has %d leaves" % (man["ncubes"], len(cubes)))
        ok = False
    for i, (cu, rec) in enumerate(zip(cubes, man["cubes"])):
        want = [s * v for v, s in rec["cube"]]
        if cu != want:
            warn("cube %d disagrees with the tree: %s vs %s" % (i, cu, want))
            ok = False
    cert = coverage_certificate(nodes, leaves, cubes, man.get("symbreak"),
                               man.get("pruned_cubes") or (), man.get("layout"))
    if args.out:
        with open(args.out, "w", newline="\n") as f:
            f.write(cert)
        print("wrote %s" % args.out)
    else:
        sys.stdout.write(cert)
    print("tree/manifest agreement: %s" % ("OK" if ok else "MISMATCH"))
    return 0 if ok else 1


def load_manifest(d):
    p = os.path.join(d, "manifest.json")
    if not os.path.isfile(p):
        die("no manifest.json in %s" % d)
    with open(p) as f:
        return json.load(f)


def cmd_verify(args):
    """Byte-level check that every emitted cube CNF is exactly

           p-line + [symbreak clauses] + base body + cube unit clauses

    i.e. that the splitter only ever *added* clauses, and that the header counts
    agree with what is actually in the file.  This is the check that catches the
    only realistic way a C2C splitter can lie: a wrong clause count or a dropped
    base clause.
    """
    d = args.dir
    man = load_manifest(d)
    base = man["base"]
    if not os.path.isfile(base):
        die("base CNF %s is not reachable from here; run verify where the base "
            "lives (or pass a split made with --format cube)" % base)
    bd = blob_of(base, xor_expand=man.get("xor_expanded", False))
    blob = bd["blob"]
    # expected extra (symbreak) bytes
    extra = b""
    if man["symbreak"].get("mode") == "min-rot":
        P = man["layout"]["P"]
        # same namespace as cmd_split: above the --expand-xor variables
        sink = ClauseSink(bd["nvars"])
        add_min_rotation(sink, P)
        extra = "".join(" ".join(map(str, c)) + " 0\n"
                        for c in sink.clauses).encode()
    n_plain = count_terminators(blob)
    n_extra = count_terminators(extra)
    # count_terminators() already counts preserved 'x' lines (they end in a
    # 0 token), so there is no separate term for them.
    n_xor_kept = 0
    problems = []
    for rec in man["cubes"]:
        name = rec.get("cnf") if man["format"] == "full" else None
        if name is None:
            cube_file = os.path.join(d, rec["cube_file"])
            cube = [v * s for v, s in rec["cube"]]
            if not os.path.isfile(cube_file):
                problems.append("%s missing" % rec["cube_file"])
                continue
            got = [int(t) for t in open(cube_file).read().split() if int(t) != 0]
            if got != cube:
                problems.append("%s cube mismatch %s vs %s" % (rec["name"], got, cube))
            continue
        path = os.path.join(d, name)
        with open(path, "rb") as f:
            data = f.read()
        nl = data.find(b"\n")
        head = data[:nl].split()
        if len(head) != 4 or head[0] != b"p":
            problems.append("%s: bad header %r" % (name, data[:nl][:40]))
            continue
        nv, nc = int(head[2]), int(head[3])
        cube = [v * s for v, s in rec["cube"]]
        off = nl + 1 + len(extra)
        if data[nl + 1:off] != extra:
            problems.append("%s: symbreak clause block differs" % name)
            continue
        if data[off:off + len(blob)] != blob:
            problems.append("%s: base body differs from %s" % (name, base))
            continue
        tail = data[off + len(blob):]
        units = [int(t) for t in tail.split() if int(t) != 0]
        if units != cube:
            problems.append("%s: cube units %s != %s" % (name, units, cube))
            continue
        want_c = n_plain + n_extra + n_xor_kept + len(cube)
        if nc != want_c:
            problems.append("%s: header says %d clauses, file contains %d"
                            % (name, nc, want_c))
        if nv != man["out_nvars"]:
            problems.append("%s: header says %d vars, manifest says %d"
                            % (name, nv, man["out_nvars"]))
    if problems:
        for p in problems:
            print("FAIL %s" % p)
        print("verify: FAILED (%d problems)" % len(problems))
        return 1
    print("verify: OK -- %d cube file(s), each is base+extra+cube, headers correct"
          % len(man["cubes"]))
    return 0


def cmd_status(args):
    d = args.dir
    man = load_manifest(d)
    n = man["ncubes"]
    sat = []
    unsat = []
    unknown = []
    missing = []
    for rec in man["cubes"]:
        base = os.path.join(d, rec["name"])
        res = base + ".res"
        if not os.path.isfile(res):
            missing.append(rec["name"])
            continue
        txt = open(res).read().split()
        verdict = " ".join(txt[1:3]) if len(txt) >= 2 else "s UNKNOWN"
        if "UNSATISFIABLE" in verdict:
            unsat.append(rec["name"])
        elif "SATISFIABLE" in verdict:
            sat.append(rec["name"])
        else:
            unknown.append(rec["name"])
    print("cubes      %d" % n)
    print("unsat      %d" % len(unsat))
    print("sat        %d" % len(sat))
    print("unknown    %d" % len(unknown))
    print("missing    %d" % len(missing))
    cond = man.get("conditional")
    if cond:
        print("NOTE       this split used conditional symmetry breaking "
              "(symbreak=%s); a verdict is conditional on c2c_plan.md sec. 4."
              % man["symbreak"].get("mode"))
    if sat:
        print("verdict    SATISFIABLE (base CNF)%s" % ("" if not cond else " [conditional]"))
        for s in sat[:8]:
            print("           witness cube: %s" % s)
        return 0
    if unsat and len(unsat) == n:
        print("verdict    UNSATISFIABLE (base CNF)%s" % ("" if not cond else " [conditional]"))
        return 0
    print("verdict    PENDING (%d cubes outstanding)" % (n - len(unsat)))
    return 1


def cmd_apply(args):
    """Materialise one cube CNF from a cube file (for on-the-fly runners)."""
    hdr = read_header(args.base)
    sink = ClauseSink(hdr.nvars)
    if args.symbreak == "min-rot":
        scan = scan_cnf(args.base)
        lay, _ = detect_layout(scan)
        if not lay.get("P"):
            die("--symbreak min-rot needs the word block; detection failed")
        add_min_rotation(sink, lay["P"])
    cube = []
    with open(args.cube) as f:
        for t in f.read().split():
            v = int(t)
            if v:
                cube.append(v)
    blob, xorinfo, n_base, n_xor = blob_of(args.base, xor_expand=args.expand_xor)
    extra = b""
    if sink.clauses:
        extra = "".join(" ".join(map(str, c)) + " 0\n"
                        for c in sink.clauses).encode()
    nv = max(hdr.nvars, sink.nvars)
    if args.expand_xor and n_xor:
        nv = max(nv, xorinfo[0])
    write_cube_cnf(blob, extra, args.out, nv,
                   n_base + len(sink.clauses) + len(cube), cube)
    print("wrote %s (%d cube literals)" % (args.out, len(cube)))
    return 0


# ----------------------------------------------------------------------------
# CLI
# ----------------------------------------------------------------------------


def main(argv=None):
    ap = argparse.ArgumentParser(
        prog=PROG,
        description="Cube-and-Conquer splitter for Langton's-Ant periodic-word "
                    "SAT encodings (pure stdlib).",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="""
examples
  # what is in this CNF?
  python3 c2c_split.py stats --base p104_block_plain.cnf

  # 64 disjoint, exhaustive, word-prefix cubes; one CNF per cube
  python3 c2c_split.py split --base p104_block_plain.cnf --cubes 64 \\
      --vars word --order prefix --out-dir cubes104

  # cubes over the first heading decisions, chosen by propagation lookahead
  python3 c2c_split.py split --base p104_block_plain.cnf --cubes 32 \\
      --vars d:1-4 --order lookahead --out-dir cubes104d

  # with the (conditional!) necklace symmetry break
  python3 c2c_split.py split --base p104_block_plain.cnf --cubes 64 \\
      --vars word --symbreak min-rot --out-dir cubes104sym

  # afterwards
  bash cubes104/run_parallel.sh                 # JOBS=16 by default
  python3 c2c_split.py status --dir cubes104    # SAT / UNSAT / PENDING
  python3 c2c_split.py cover  --dir cubes104    # exhaustiveness certificate
""")
    sub = ap.add_subparsers(dest="cmd")

    p = sub.add_parser("stats", help="describe a CNF and detect the encoder layout")
    p.add_argument("--base", required=True)
    p.set_defaults(func=cmd_stats)

    p = sub.add_parser("split", help="build the cube tree and emit one CNF per cube")
    p.add_argument("--base", required=True, help="input CNF (DIMACS, may contain x-lines)")
    p.add_argument("--cubes", type=int, default=16, help="number of leaves (default 16)")
    p.add_argument("--vars", default="auto",
                   help="decision-variable pool: auto|word|all|w:IDX|d:IDX|z:IDX|u:IDX|VARSPEC")
    p.add_argument("--order", default="prefix",
                   choices=("prefix", "bitrev", "random", "lookahead"),
                   help="order in which pool variables are split on")
    p.add_argument("--seed", type=int, default=0)
    p.add_argument("--symbreak", default="none", choices=("none", "min-rot"),
                   help="min-rot = necklace constraint (CONDITIONAL, see c2c_plan.md)")
    p.add_argument("--out-dir", required=True)
    p.add_argument("--format", default="full", choices=("full", "cube"),
                   help="full: one self-contained CNF per cube; cube: only .cube files")
    p.add_argument("--expand-xor", action="store_true",
                   help="expand 'x' lines into plain clauses (adds aux vars)")
    p.add_argument("--keep-xor", action="store_true",
                   help="silence the warning about x-lines (use an XOR solver)")
    p.add_argument("--prune-propagated", action="store_true",
                   help="drop cubes that unit propagation already refutes (sound)")
    p.add_argument("--lookahead-pool", type=int, default=16,
                   help="candidates scored per split in --order lookahead")
    p.add_argument("--lookahead-budget", type=int, default=200000,
                   help="clause visits per propagation probe")
    p.add_argument("--lookahead-seconds", type=float, default=30.0,
                   help="wall-clock budget per split decision for --order "
                        "lookahead (0 = unlimited); on expiry the splitter "
                        "falls back to the first free variable")
    p.add_argument("--jobs", type=int, default=16, help="cores for run_parallel.sh")
    p.add_argument("--solver", default="kissat",
                   help="solver command template for run_parallel.sh "
                        "(kissat|cadical|paraFROST or a raw command with {cnf})")
    p.set_defaults(func=cmd_split)

    p = sub.add_parser("cover", help="print/verify the exhaustiveness certificate")
    p.add_argument("--dir", required=True)
    p.add_argument("--out")
    p.set_defaults(func=cmd_cover)

    p = sub.add_parser("verify", help="check every emitted cube CNF byte by byte")
    p.add_argument("--dir", required=True)
    p.set_defaults(func=cmd_verify)

    p = sub.add_parser("status", help="aggregate .res files into a verdict")
    p.add_argument("--dir", required=True)
    p.set_defaults(func=cmd_status)

    p = sub.add_parser("apply", help="base CNF + one cube file -> one CNF")
    p.add_argument("--base", required=True)
    p.add_argument("--cube", required=True)
    p.add_argument("--out", required=True)
    p.add_argument("--symbreak", default="none", choices=("none", "min-rot"))
    p.add_argument("--expand-xor", action="store_true")
    p.set_defaults(func=cmd_apply)

    args = ap.parse_args(argv)
    if not getattr(args, "cmd", None):
        ap.print_help()
        return 2
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
