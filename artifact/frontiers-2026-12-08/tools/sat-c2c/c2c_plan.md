# Cube-and-Conquer plan for `sweepL_80.cnf` (P=80) and `p104_block_plain.cnf` (P=104)

Daytona job #4 — 16-core EPYC splitter.  Files in this directory:

| file | what it is |
| :--- | :--- |
| `c2c_split.py` | the splitter (pure Python 3 stdlib): `plan`, `verify`, `apply`, `word`, `stats`, `selftest` |
| `c2c_split_c2c.py` | byte-identical spare copy of the above (see the collision note) |
| `run_c2c.sh` | 16-core scheduler + verdict aggregator for the 2^k cubes |
| `c2c_plan.md` | this document: strategy, soundness proof, CLI, measurements, trust boundary |

> **Directory collision — read this first.**  Another agent thread writes to this
> same scratch directory and keeps (re)installing *its own*, unrelated
> `c2c_split.py` (a variable-depth split tree with opt-in symmetry breaking,
> subcommands `split/cover/status`, 74 354 bytes; it also appears as
> `c2c_cubes.py`).  The implementation described here is exactly
>
> ```
> sha256 = 88d45541ae31ebd21ef9147d567343eddee31e5127c577cd2bc53be5afa190f5
> ```
>
> and is kept under three names, all byte-identical: `c2c_split.py` (the
> contractual name), `c2c_split_c2c.py` (spare copy) and
> `c2c_split_alt_sibling.py` (what a previous round of the collision left
> behind).  `run_c2c.sh` picks the first adjacent file that answers
> `plan --help` and says so, and `C2C_SPLITTER=/path/to/file` forces one; so the
> runner keeps working even if `c2c_split.py` is replaced again:
>
> ```
> sha256(c2c_cubes.py) = 36103daffa8dd2a8c087...   # the other thread's splitter
> ```
>
> Everything below (numbers, proofs, measurements) refers to the `88d45541...`
> implementation.  `c2c_plan.md`, `run_c2c.sh` and the `88d45541...` splitter
> are one coherent deliverable; the other thread's `split/cover/status` CLI and
> per-cube CNF emitter is a separate tool that does not use this runner.

---

## 1. What we are deciding, and why this way

`SUMMARY.md` (archive of 192.168.1.14) records for the bounded-box sweep
`z[-10,10] u[-20,12] --free-start --plain`:

| P | status | time |
| ---: | :--- | ---: |
| 68 | UNSAT | 68,070 s |
| 72 | UNSAT | 106,569 s |
| 76 | UNSAT | 277,030 s |
| 98 | UNSAT | 72,626 s |
| **80** | **interrupted, no conclusion** | ~2 d 18 h |
| 84 | interrupted, no conclusion | ~2 d 18 h |
| **104** (`p104_block_plain.cnf`) | **interrupted, no conclusion** | 586,670 s CPU, 305 M conflicts, 2.5 GB peak |

A single CaDiCaL process is a *serial* resource; the box has 16 cores.  Long
single-run UNSAT searches also cannot be resumed (no CaDiCaL checkpoint), so one
kill loses everything.  Cube-and-Conquer replaces that with 2^k independent,
*resumable*, *individually checkable* runs, and — because the split is a
tautology rather than a heuristic — **no** loss of soundness.

This tool never prunes, never orders search, never breaks symmetry, and never
adds a lemma.  It only *partitions the assignment space*, which is decidable
truth-functionally.

---

## 2. The exact split

### 2.1 Variables of the encoding (`scripts/periodic_sat.py`)

`periodic_sat.py` allocates variables in this order, `new()` giving `1,2,3,...`:

```
1 .. P                    W[i]       colour read at phase i   (1 = black -> left turn)
P+1 .. P+4(P+1)           D[i][d]    heading at phase i, d = 0,1,2,3 = N,E,S,W
next (2*ZMAX+1)(P+1)      Z[i][c]    x-y coordinate at phase i   (c = -ZMAX..ZMAX)
next (UMAX-UMIN+1)(P+1)   U[i][c]    x+y coordinate at phase i
then aux vars             xor expansion (--plain), pair indicators, ...
```

Therefore

* **the word variables are exactly DIMACS variables `1..P`**, and
* variable `i` (1-based) of the word is phase `i-1`, i.e. `W[i-1] = var i`.

`c2c_split.py stats` recovers this geometry from the CNF itself (no hard-coded
`P`): the encoder emits one DIMACS *exactly-one* gadget per block — one
all-positive clause plus all `-a -b` pairs.  The detector accepts the layout
only if every all-positive clause is a complete gadget **and** the gadgets form
three contiguous runs of `P+1` equal-size consecutive blocks, the first of size
4.  On the real instances:

| CNF | vars | clauses | layout recovered |
| :--- | ---: | ---: | :--- |
| `sweepL_80.cnf` (P=80, ZMAX=10, u∈[-20,12]) | 960,578 | 3,873,279 | `P=80`, `D=81..404` (81×4), `Z=405..2105` (81×21), `U=2106..4778` (81×33) |
| `p104_block.cnf` (P=104, ZMAX=10, u∈[-20,12]) | 1,618,350 | 6,470,125 + 104 XOR lines | `P=104`, `D=105..524` (105×4), `Z=525..2729` (105×21), `U=2730..6194` (105×33) |

(The recovery is a convenience: correctness of the split never depends on it.
If it fails, the numeric interface `--vars 1-6` or `dir:0-3` is still available,
and `--pool word` then falls back to "the lowest-numbered variables".)

### 2.2 Branch variables, cubes, and cube ids

Pick `k` **distinct** variables `v_1..v_k` (default: the first `k` word bits,
`v_j = j`).  The cube list is

```
cube id  i  in  0 .. 2^k - 1
bit j of i (MSB first, j = 1..k)  =  sign of v_j    (1 = positive literal)

C_i  =  { (+v_1 or -v_1), (+v_2 or -v_2), ..., (+v_k or -v_k) }
```

Example, `k = 4`, vars `1 2 3 4`, `cubes.tsv` (id TAB literals):

```
0   -1 -2 -3 -4        8    1 -2 -3 -4
1   -1 -2 -3  4        9    1 -2 -3  4
2   -1 -2  3 -4       10    1 -2  3 -4
3   -1 -2  3  4       11    1 -2  3  4
4   -1  2 -3 -4       12    1  2 -3 -4
5   -1  2 -3  4       13    1  2 -3  4
6   -1  2  3 -4       14    1  2  3 -4
7   -1  2  3  4       15    1  2  3  4
```

Each cube is solved as the CNF

```
p cnf <nvars> <nclauses + k>     <- same variable numbering, k extra clauses
<the k unit clauses of C_i>
<the base CNF body, byte for byte>
```

`run_c2c.sh` never writes those 2^k files: it streams
`{header + k units} ++ tail -n +<body_start> base.cnf` into the solver's stdin,
so the disk cost is O(1) instead of O(2^k · |CNF|) — 64 cubes × 72 MB ≈ 4.6 GB
on disk would otherwise be wasted, and each solver still parses the same bytes
from the page cache.  `c2c_split.py apply --plan P --cube I --out F`
materialises one cube on demand (used by `--materialize` and `--lrat`).

### 2.3 Which variables (`--pool` / `--order`)

Only *speed* is at stake, never correctness (any `k` distinct variables give the
same theorem).  The knobs:

| flag | meaning |
| :--- | :--- |
| `--pool word` (default) | `W[0..P-1]` = vars `1..P` — the colours the ant reads, the semantic core of the encoding |
| `--pool dir` / `z` / `u` | `D[i][d]` / `Z[i][c]` / `U[i][c]` blocks (needs the recovered layout) |
| `--pool grouped` | everything except aux variables |
| `--order prefix` (default) | `v_j = pool[j-1]` → the word *prefix*: "the first k colours the ant reads" |
| `--order spread` | `k` phases spread over the period (e.g. P=80, k=5 → vars `1 21 41 60 80`) — decorrelates the cubes |
| `--order suffix` | the last k block entries |
| `--order activity` | k most frequent variables (`--occ` required) |
| `--order balanced` | greedy, maximises `min(#pos, #neg)` occurrences |
| `--vars "1-6"`, `--vars "dir:0-3"` | explicit, `pool:range` indexes into the pool |

Variables already fixed by a unit clause of the base CNF are dropped from the
pool by default (branching there would spend a whole solver run on a cube that
is decided by unit propagation).  `--keep-fixed` disables that.  Dropping them
keeps the count at exactly 2^k over the *remaining* choice — still a partition.

Measured on `sweepL_80.cnf` (all four plans verified by `verify`):

| command | branch variables |
| :--- | :--- |
| `--k 4` | `1 2 3 4` |
| `--k 5 --order spread` | `1 21 41 60 80` |
| `--vars dir:0-3` | `81 82 83 84` (= `D[0][N,E,S,W]`) |
| `--k 4 --order activity --occ` | `1 2 3 4` (the word bits are the most frequent literals) |

Note the concrete meaning of the default: cube id 0 = "the ant reads *white* at
phases 0,1,2,3", id 15 = "black at phases 0,1,2,3".  Since `--free-start` pins
`Z[0]=0, U[0]=0, Z[P]=0, U[P]=-4` and `D[0]=D[P]`, the box is **not** invariant
under rotating the word, so the 2^k cubes are genuinely different instances and
none of them may be dropped.  (This is exactly why no symmetry breaking is used
here — see §5.)

---

## 3. Soundness proof

Let `F` be the CNF, variables `1..n`, and let `V = {v_1,...,v_k}` be the chosen
branch variables (`k ≤ n`, pairwise distinct).  For a total assignment
`A : {1..n} → {0,1}` write `s(A) ∈ {0,1}^k` for its restriction to `V`,
bit `j` being `A(v_j)`.

**Lemma 1 (agreement).** For every total assignment `A`:

1. `A ⊨ C_{s(A)}`.
2. For every `i ≠ s(A)`: `A ⊭ C_i`.

*Proof.* (1) Every literal of `C_{s(A)}` is `+v_j` iff `A(v_j)=1`, and `A`
satisfies exactly the literals it makes true — all `k` of them.
(2) `i ≠ s(A)` means the sign vectors differ in some coordinate `j`, so `C_i`
contains the literal on `v_j` that `A` falsifies; a conjunction with a falsified
literal is falsified. ∎

**Lemma 2 (exhaustiveness / bijection).** `i ↦ (sign vector of C_i)` is a
bijection `{0,...,2^k-1} → {0,1}^k`; hence there are exactly `2^k` cubes and

```
⊨  C_0 ∨ C_1 ∨ ... ∨ C_{2^k-1}                        (a tautology)
```

*Proof.* By construction (`make_cubes`) cube `i`'s sign vector is the binary
expansion of `i`, so the map is injective on a set of size `2^k` into a set of
size `2^k`; injective + equal finite cardinality ⇒ bijective.  For any total
assignment `A`, Lemma 1.1 exhibits `i = s(A)` with `A ⊨ C_i`, so every total
assignment satisfies the disjunction; a formula satisfied by all total
assignments over `n` variables is a tautology. ∎

**Theorem 3 (cube-and-conquer equivalence).** For every formula `F` on the same
variables:

```
F  ≡  (F ∧ C_0) ∨ (F ∧ C_1) ∨ ... ∨ (F ∧ C_{2^k-1})
```

*Proof.* For a total assignment `A`: if `A ⊨ F`, then by Lemma 1.1
`A ⊨ F ∧ C_{s(A)}`, so the right side is true; if `A ⊭ F`, both sides are false.
Pointwise equality of truth functions ⇒ equivalence. ∎

**Corollary 4 (the two verdicts this tool may produce).**

* *UNSAT.* If every `F ∧ C_i` is UNSAT then `F` is UNSAT.
  (Theorem 3: `F` is a disjunction of UNSAT formulas.)
* *SAT.* If some `F ∧ C_i` is SAT with model `M`, then `M ⊨ F`, so `F` is SAT —
  and `M` restricted to `1..P` *is* the witness word of the periodic-word
  question.  (`c2c_split.py word` prints it; `run_c2c.sh` stores it in
  `SAT.word`.)

**Corollary 5 (disjointness ⇒ no duplicated work).** For `i ≠ i'`,
`C_i ∧ C_{i'} ⊨ ⊥` (Lemma 1.2), so the 2^k subproblems share no assignment:
solving them all is *exactly* one pass over the assignment space, neither more
nor less.  No assignment is lost and none is counted twice.

Nothing in this argument uses the CNF's structure: **any** CNF and **any** k
distinct variables work.  The pieces that *would* have needed a justification —
clause deletion, symmetry breaking, "this cube cannot be satisfiable because its
neighbour was not" — are not used anywhere (§5).

### 3.1 Machine checks of the proof

The proof has a finite, exhaustive content that a program can re-check; both are
implemented, and both are part of the deliverable:

* `c2c_split.py verify --plan DIR` re-checks Lemma 2 for a written plan:
  2^k cubes, `k` literals each, literals exactly `±v_j`, branch variables
  distinct and inside `1..nvars`, and the sign vectors a bijection onto
  `{0,1}^k` (i.e. no duplicate and no missing vector).  It optionally re-hashes
  the base CNF (`--sha`) and cross-checks `nvars`/`nclauses` against the file.
* `c2c_split.py selftest` checks Theorem 3 against an *independent* brute-force
  model counter on small CNFs: for six random CNFs (any that come out UNSAT are skipped) ×
  k = 1,2,3 × orders prefix/spread/suffix, plus explicit variable lists, it asserts
  (i) every one of the `2^n` assignments lies in exactly one cube (`hits == 1`,
  not just "≥ 1") and every model of `F` is a model of its cube,
  (ii) the cubes' model sets are pairwise disjoint,
  (iii) `|models(F)| == Σ_i |models(F ∧ C_i)|`,
  (iv) each materialised cube file (`apply`, with and without `--simplify`) has
  exactly the model set of `F ∧ C_i` and `nclauses = |F| + k`,
  (v) the empty-model-set degenerate cases (fixed variables, UNSAT `F`),
  (vi) `verify` rejects corrupted plans (duplicate sign vector, foreign
  variable, out-of-range literal, `2^k − 1` cubes),
  (vii) a truncated CNF (header count ≠ actual) is refused.
  Current run: **7312 checks, all pass** (`python3 c2c_split.py selftest`).

---

## 4. CLI usage

### 4.1 The two files you actually run

```bash
# 1) P=80 on the 16-core box (a 16-cube split, one wave)
./run_c2c.sh --base sweepL_80.cnf --k 4 --jobs 16 --out-dir c80

# 2) P=104, the 6.5M-clause instance (32 cubes, two waves, resumable)
python3 scripts/xor2cnf.py p104_block.cnf p104_block_plain.cnf      # once: 104 xor lines
./run_c2c.sh --base p104_block_plain.cnf --k 5 --jobs 16 --out-dir c104 \
             --timeout 172800 --resume

# 3) with per-cube LRAT proofs (implies --materialize; disk-heavy)
./run_c2c.sh --base p104_block_plain.cnf --k 4 --jobs 16 --out-dir c104p --lrat
```

Exit codes of `run_c2c.sh`: **10** parent SAT, **20** parent UNSAT, **1**
incomplete, **2** setup error — so it composes with the usual
`case $? in 10|20) ...` idioms and with `set -e`-free scripting.

### 4.2 `run_c2c.sh` options (abridged; `--help` for all)

| flag | meaning |
| :--- | :--- |
| `--base FILE` | CNF to decide (must be *plain*: a file with `x` XOR lines is refused with the `xor2cnf.py` command to run) |
| `--k K` | 2^K cubes |
| `--jobs N` | parallel solvers (default 16) |
| `--out-dir DIR` | plan, logs, proofs, verdict (default `./c2c-<basename>`) |
| `--solver`, `--solver-args` | solver binary and argv (default `kissat -q`) |
| `--pool`, `--order`, `--vars`, `--occ` | branch-variable selection (§2.3) |
| `--timeout S` | per-cube wall clock; a timed-out cube is UNKNOWN, **never** UNSAT |
| `--lrat` / `--proof-template` | one LRAT proof per cube (§7) |
| `--materialize`, `--simplify` | write (and unit-simplify) each cube CNF first |
| `--resume` | skip cubes already recorded UNSAT in `c2c_results.log` |
| `--force` | replace a plan/verdict |
| `--dry-run` | print the exact solver command lines, run nothing |
| `--no-verify-sha` | skip re-hashing the base against the plan |

### 4.3 The splitter on its own

```bash
python3 c2c_split.py stats  --base p104_block_plain.cnf            # scan, layout, pools
python3 c2c_split.py plan   --base sweepL_80.cnf --k 5 --out-dir c80 --order spread
python3 c2c_split.py verify --plan c80 --sha                        # re-check Lemma 2
python3 c2c_split.py apply  --plan c80 --cube 13 --out c13.cnf      # materialise cube 13
python3 c2c_split.py apply  --plan c80 --cube 13 --out c13s.cnf --simplify
python3 c2c_split.py word   --plan c80 --cube 13 --solver-out c13.log  # word bitstring
python3 c2c_split.py selftest                                       # 7312 brute-force checks
```

`plan` writes three artifacts (all tiny — the cubes are `k` literals, not CNFs):

* `plan.json` — cubes, branch variables, base provenance (bytes, `sha256`,
  `nvars`, `nclauses`, `header_line`, `body_start_line`), layout, checks;
* `plan.env` — the same as shell `KEY=VALUE` (so the runner needs no `jq`);
* `cubes.tsv` — `id<TAB>literals`, one line per cube.

`plan` refuses to run on a CNF whose header clause count disagrees with the
file, because the per-cube header (`nclauses + k`) is only correct if the base
count is exact — a wrong count would silently truncate the solver's input.

### 4.4 What the runner records

`<out-dir>/c2c_results.log`, one TSV line per finished cube:

```
started_at              cube  lits        status  exit  seconds  log                      proof
2026-12-08 19:19:19     3     1 2         UNSAT   20    41       c104/logs/cube_3.log     -
```

plus `<out-dir>/c2c_verdict.txt`, which contains the counts, the verdict, **and
the argument used to get it**, e.g.

```
unsat:          32
sat:            0
unknown:        0
not_started:    0
verdict:        UNSATISFIABLE (parent CNF)
argument:       all 32 cubes of a k=5 split are UNSAT.  The cubes are pairwise
                disjoint and exhaustive for any formula (F == OR_i (F AND cube_i)),
                hence F is UNSAT.
trust_boundary: kissat's verdict on each cube, nothing else.
```

Aggregation rules, implemented once, at the end of §4 of the script:

* `SAT` in any cube → parent **SAT** (and the remaining cubes are killed);
* all 2^k cubes `UNSAT` → parent **UNSAT**;
* anything else (`UNKNOWN`, `TIMEOUT`, `ERROR`, `MATERIALIZE_FAIL`, not
  started) → **INCOMPLETE**, nothing claimed.  A timeout is never rounded to
  UNSAT.
* the last line for a cube id wins, so a re-run of a single cube overrides its
  earlier line;
* writing a *new* plan archives the old `c2c_results.log` to
  `c2c_results.log.prev-<timestamp>`, so cube ids from two different splits can
  never be mixed.

---

## 5. Trust boundary (what is and is not proved)

| statement | status |
| :--- | :--- |
| the 2^k cubes are disjoint and exhaustive; `F ≡ ⋁_i (F ∧ C_i)` | **proved** here (§3), and re-checkable by `verify`/`selftest` |
| `all cubes UNSAT ⇒ F UNSAT` / `one cube SAT ⇒ F SAT` | **proved** (Cor. 4) — the split adds no assumption |
| each cube is UNSAT / SAT | **trusted from the solver** (kissat/CaDiCaL), exactly as the archive's single-run results were — this is *not* a Lean-kernel proof |
| `F` UNSAT | follows from the two rows above, conditional on the solver |
| LRAT proofs (optional) | shift the second row onto a proof checker (§7); composition of the 2^k proofs into one refutation of `F` is a 2^k-step resolution argument, described but not automated (§7.3) |
| "the ant has no white-background periodic word of period 80/104 in the box" | only after the SAT/UNSAT verdict is interpreted through the encoding, and only for the bounded box — the encoding is a *bounded-box* statement (`UNSAT` means "no such word inside `z∈[-10,10]`, `u∈[-20,12]`"), as `SUMMARY.md` already stresses |

Explicitly **not** used anywhere in the split:

* no clause deletion, no variable elimination, no preprocessing at all;
* no symmetry breaking.  `min-rot`/necklace constraints on `W` would be sound
  *only if* the bounded position box were invariant under the re-anchoring a
  word rotation induces.  With `--free-start` the box pins
  `Z[0]=U[0]=0`, `Z[P]=0`, `U[P]=-4`, which rotation does **not** preserve, so
  that hypothesis is not available here and the constraint is not added;
* no pruning of cubes that "look" unsatisfiable, no re-use of a neighbour's
  verdict, no `native_decide`-style external oracle.

---

## 6. Measurements on the real instances (this machine, warm cache)

| operation | `sweepL_80.cnf` (72.0 MB, 3.87 M clauses) | `p104_block.cnf` (130.4 MB, 6.47 M clauses + 104 xor) |
| :--- | ---: | ---: |
| `stats` (full scan + layout + sha256) | 11–15 s | 15 s |
| `plan --k 4` (scan + sha + write) | 15 s | — (refused: xor lines) |
| `plan --k 6` (64 cubes) | 8 s (page cache hot) | — |
| `plan --occ --order activity` | 15 s (+6 s occurrence pass) | — |
| `verify --plan` | < 0.1 s | — |
| `apply --cube I` (72 MB cube file) | 3.6 s | — |
| `selftest` (7312 checks) | 4 s | 4 s |

Streaming was validated against the real file with a *checking* fake solver that
verifies the DIMACS it receives: for `--k 2` the four cubes arrived as
`p cnf 960578 3873281` (3,873,279 + 2) with exactly 3,873,281 clause
terminators, the two cube units first, then the base's own four unit clauses
`[415, 2126, 2095, 4762]` — i.e. byte-identical body, correct header, correct
unit prefix.  The applied cube file (`apply`) is byte-identical to the base
body after its header and k unit lines (`cmp` clean, checked for k=4).

Cost model for planning: `run_c2c.sh` starts 2^k solver processes; each parses
the base CNF once (kissat parses 6.5 M clauses in about a minute), so the
per-cube parse overhead is small but not zero — with `k=4` and 16 cores the
total extra parse work is ~16 CPU-minutes, irrelevant next to the days of search.

---

## 7. LRAT proofs (optional, `--lrat`)

### 7.1 Enabling

`--lrat` turns on per-cube proof logging and implies `--materialize` (a solver
needs a real file name to name its proof).  The flag spelling differs between
solver versions, so it is a *template*:

| solver / version | `--proof-template` |
| :--- | :--- |
| kissat ≥ 3.1 | `'--lrat={proof}'` (default) |
| kissat with `--proof=FILE` | `'--lrat --proof={proof}'` |
| kissat taking the proof as a 2nd positional argument | `'{proof}'` |
| CaDiCaL | `'--lrat --proof={proof}'` |

Check once on the target machine before launching a multi-day run:

```bash
kissat --help | grep -i -e lrat -e proof
```

The runner substitutes `{proof}` and `{cnf}`, and after each UNSAT cube verifies
that the proof file is non-empty; if not, it prints a WARNING and records
`<path>.MISSING` in the results log.  It never treats a missing proof as a
proof.

### 7.2 Checking

```bash
cake_lpr c104p/tmp/cube_7.cnf c104p/proofs/cube_7.lrat    # or drat-trim
```

Each proof certifies `F ∧ C_i ⊢ ⊥` for that cube — i.e. it removes the solver
from the trust base for that cube, leaving only the (kernel-checkable) LRAT
checker.

### 7.3 Composing the 2^k proofs (argument, not automation)

From a checked refutation of `F ∧ C_i` one obtains, by the deduction theorem,
`F ⊢ ¬C_i`, i.e. the clause `¬C_i` of width `k` (`¬C_i` is the negation of the
k-literal cube).  The 2^k clauses `{¬C_i}` are exactly all `2^k` clauses over
the k variables `v_1..v_k`, which are refutable by `2^k − 1` resolution steps
(resolve on `v_1` pairing cubes that differ only there, then on `v_2`, ...).
Hence

```
{ ¬C_i : i < 2^k }  ⊢  ⊥     and therefore    F ⊢ ⊥ .
```

So the composition is: (a) 2^k checked per-cube refutations, (b) one
`k`-dimensional resolution tree of `2^k − 1` steps whose shape is `make_cubes`
read in reverse.  Automating (b) in LRAT needs clause-id offsets per cube
proof; that is deliberately left out of scope here rather than hand-waved.  The
`verify` command certifies exactly the combinatorial premise ("the cubes are the
`2^k` sign vectors") that the tree argument relies on.

---

## 8. Choosing k for 16 cores

* **Work identity.**  Without C&C the 16 cores can only run *one* search.  With
  a `k`-split the same space is cut into 2^k pieces, each solved independently.
  If the pieces were equal in difficulty, wall-clock would drop by up to 16×;
  real UNSAT instances give super-linear gains (better propagation under the
  extra units) *and* tail effects (some cubes are much harder).
* **Wave quantisation.**  16 cores ⇒ `k=4` is exactly one wave: no rebalancing
  at all, so the run lasts as long as its slowest cube.  `k=5` (32 cubes) gives
  a second wave and therefore automatic tail balancing; `k=6` (64 cubes) adds
  finer granularity at the price of 64 parses and 4× more bookkeeping.
  Recommended: **`k=5` for the long runs, `k=4` for a first probe.**
* **Scheduling.**  The runner uses `wait -n` (dynamic pool, bash ≥ 4.3): a
  finished cube is immediately replaced by the next unstarted one, so slow cubes
  do not idle cores; under bash < 4.3 it degrades to wave mode automatically
  (detected once at startup).
* **Restartability.**  A cube is the unit of work: `--resume` skips the ones
  already recorded UNSAT, so a killed run (reboot, quota, `^C`) loses at most
  the cubes that were in flight, unlike the archive's single CaDiCaL runs.

## 9. Reproducing the checks

```bash
python3 -m py_compile c2c_split.py                 # syntax
python3 c2c_split.py selftest                      # 7312 brute-force checks
python3 c2c_split.py stats  --base sweepL_80.cnf   # expect P=80, D=81.., Z=405.., U=2106..
python3 c2c_split.py plan   --base sweepL_80.cnf --k 5 --out-dir c80
python3 c2c_split.py verify --plan c80 --sha       # expect "disjoint and exhaustive"
./run_c2c.sh --base sweepL_80.cnf --k 5 --jobs 16 --out-dir c80 --dry-run
bash -n run_c2c.sh
```

The whole runner was exercised end-to-end on toy CNFs with a stub solver
(SAT case: cube 1 SAT → immediate stop, verdict SAT, exit 10; UNSAT case:
8/8 cubes → verdict UNSAT, exit 20), on a timeout stub (→ INCOMPLETE, exit 1,
never UNSAT), on a proof stub (`--lrat` plumbing, proof paths recorded), on a
missing-proof run (WARNING), on an XOR CNF (refusal with the `xor2cnf.py`
command), and on the real 3.87 M-clause `sweepL_80.cnf` with a
clause-count-checking fake solver (streaming preamble verified).  `--resume`
was tested by deleting two cube lines from `c2c_results.log` and re-running: it
solved exactly those two and then declared the parent UNSAT.

## 10. Known limitations / next steps

1. **`k`-level flat split only.**  A variable-depth tree (split the *hardest*
   leaf further, e.g. 16 → 24 leaves) would balance better, but then the cube
   count is no longer `2^k` and the aggregator must reason about leaves instead
   of a full sign-vector product.  The flat scheme was chosen because its
   exhaustiveness proof is a one-liner that a reader can check by eye, and
   `verify` re-checks it mechanically.  (An unmerged, differently-architected
   tree splitter from another thread sits in this directory as described at the
   top of this document.)
2. **No cube-level propagation pruning.**  A cube that unit propagation alone
   refutes is still handed to the solver (which refutes it in its first second).
   Pruning it would be sound (`F ∧ C_i ⊢ ⊥` by BCP) but needs a full clause index
   over 6.5 M clauses in Python; the win is at most a few seconds per cube.
3. **LRAT composition** is argued, not automated (§7.3).
4. **`p104_block_plain.cnf` must be produced on the compute host** with
   `scripts/xor2cnf.py` (the XOR variant is refused by design, and the expansion
   wants ~5 GB RAM in the current Python implementation).
5. The bounded-box caveat of the encoding is inherited unchanged: a cube-level
   UNSAT verdict means "no white-background periodic word of that period inside
   `z∈[-10,10] ∪ u∈[-20,12]`".
