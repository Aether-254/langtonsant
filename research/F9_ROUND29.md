LANE=F9 FILE=scripts/fam17_witness_census_round29.py

# ROUND 29 — lane F9: the two `t = 5` classes, a third confirmation path, a mechanical provenance block

> **One-line result.** Round 28's inventory holds (**INHABITED 72/72**, **CLAUSE_MATCH 72/72**), and
> this lane adds what it could not do: a **full exact-arithmetic `L` census** for the only two classes
> needing `t = 5` (`N/b3/B` → `L = 123, c = true`; `W/b2/A_m-1` → `L = 79, c = false`), where the
> `solve_L` closed form and a brute-force scan agree on **30 + 30 solutions, 0 disagreements over 22
> (class, t) pairs, with the sets compared for equality**; a **THIRD confirmation path** for all 72
> triples (**THIRD_PATH = 72/72**) that PARSES `phi86, k86, o86, X86, c86, turn, lamPQ, u34, succPQ`
> out of the `.lean` text and interprets them; and a **provenance block** hashing every input and
> diffing it against round 28's published md5s (**0 `CHANGED`**). **SELFTEST_PASS = 199/199**
> (round-28's 83 re-run verbatim + 116 new), corruption control **CAUGHT = 284/284**, two consecutive
> runs **byte-identical**.

Two files written, and only these two: `scripts/fam17_witness_census_round29.py` (new) and this file. No
`.lean` edit, no `lake build`, no Lean invocation, no `git add/commit`, no network, no RNG, no writes.
`scripts/fam17_witness_census_round28.py` is imported **read-only** (bytecode writing disabled) and
`research/F8_ROUND28.md` is only read; neither is modified.

## 0. TIER statement (first, as always)

> **TIER: EVIDENCE.** External exact-integer computation, outside the Lean kernel: not a theorem, not
> `native_decide`, nothing added to the Lean trust base. **`cap86` is still BFS-derived evidence, NOT
> proved.** Every row uses the cap window and carries an `EVIDENCE` marker; an inhabitant found this way is
> **NOT a kernel `∃`** and must never be cited as one (§7).

## 1. What is new, and the read-only proof (TIER: EVIDENCE)

Round 28 answered "is class *X* populated, and where?"; round 29 answers three follow-ups that matter to
whoever tries to *close* the family: (1) the two `t = 5` classes are **analysed** — whole exact solution
set per `t`, closed form vs brute force, mechanism named (§2); (2) the `phi86`-advance half of
confirmation 4 is re-derived **from the source text** instead of a hand-written transliteration,
cross-checked two further ways and mutation-tested (§3); (3) the inputs are **auditable**, so a stale gate
record prints `CHANGED=<path>` instead of relying on a reader (§4).

`--readonly-check` parses *this* script with `ast` and lists every `open(...)` site with its mode, its
enclosing function, and the write/spawn/net call count — `open() sites: 2 -> [(151, 'rb', 'slurp'),
(663, 'r', 'audit_readonly')]`; `non-read modes: 0 | spawn/net calls: 0 | write/net modules: 0`; imports
`__future__, argparse, ast, hashlib, importlib.util, os, re, sys, time`.

Two `open()` sites, both read-only; round-28's **independent** auditor is run on this file as a second
opinion and agrees, and both facts are assertions inside the suite (T12), so a future edit that opens for
writing fails the run instead of writing silently. `hashlib.md5` is a **change detector, not a security
primitive** — it answers "are these the bytes round 28 measured?", not "are they authentic".
**Reproducibility hazard (measured):** run from the repo root — a stale `/tmp/inspect.py` shadows the
stdlib `inspect` module whenever `/tmp` is on `sys.path` and prints an unrelated 18-line ant trace, so
`--repro` warns about it.

## 2. The two `t = 5` classes: FULL exact-arithmetic `L` census (TIER: EVIDENCE)

`o = L - k*(8t-1)`, `b = 8t-1`, `cap = cap86 t = 25t-3+m`; `|sol|` is the **O(1)** closed-form count from
`(lo, hi, par)` — no scan — and `brute` is the scan over `L ∈ [0, cap]`.

```
CLASS N/b3/B#18    owner=case91_N_b3_B    inventory: t=5 L=123 c=true    [EVIDENCE]
  clause       k=3 ∧ -3-L+25*t<=0 ∧ 3-m+L-25*t<=0 ∧ (1+L+t)%2=1
  closed form  o in [t, t+m86 t], (o+t) % 2 = 1  <=>  L in [3b+t, 3b+t+m86 t], hi = cap86 t
  count        (m86 t + 1) // 2   -- 0 exactly when m86 t = 0
  t        4    5    6    7    8    9   10   11   12   13   14
  cap     97  124  149  176  201  228  253  280  305  332  357
  lo      97  122  147  172  197  222  247  272  297  322  347
  hi      97  124  149  176  201  228  253  280  305  332  357
  par      0    1    0    1    0    1    0    1    0    1    0
  |sol|    0    1    1    2    2    3    3    4    4    5    5
  brute    0    1    1    2    2    3    3    4    4    5    5   (== |sol| on all 11)
  sets at t=5 and t=14:  [123]   [348,350,352,354,356]
  ROW N/b3/B#18   closed form: 30 solutions   brute-force scan: 30   AGREE=YES
                  empty-at-t=[4]   smallest (t=5, L=123, c=true)   EVIDENCE

CLASS W/b2/A_m-1#16  owner=case91_W_b2_A  inventory: t=5 L=79 c=false   [EVIDENCE]
  clause       k=2 ∧ -2-L+16*t<=0 ∧ 3-m+L-16*t<=0 ∧ (L)%2=1
  closed form  o in [0, m86 t - 1], o % 2 = 1  <=>  L in [2b, 2b+m86 t-1], hi < cap86 t
  count        m86 t // 2         -- 0 exactly when m86 t = 0
  t        4    5    6    7    8    9   10   11   12   13   14
  cap     97  124  149  176  201  228  253  280  305  332  357
  lo      62   78   94  110  126  142  158  174  190  206  222
  hi      61   79   95  113  129  147  163  181  197  215  231
  par      1    1    1    1    1    1    1    1    1    1    1     (cap row identical)
  |sol|    0    1    1    2    2    3    3    4    4    5    5
  brute    0    1    1    2    2    3    3    4    4    5    5   (== |sol| on all 11)
  sets at t=5 and t=14:  [79]    [223,225,227,229,231]
  ROW W/b2/A_m-1#16  closed form: 30 solutions   brute-force scan: 30   AGREE=YES
                     empty-at-t=[4]   smallest (t=5, L=79, c=false)   EVIDENCE
```

At `t = 4` the `W` row has `lo = 62 > hi = 61` (the interval is empty); the `N` row has `lo = hi = 97`
with `par = 0`, a single *odd* point against an even-parity demand. `AGREE` means the two **sets** are
equal, not just their sizes: 22/22 rows (round 28 compared only the smallest member, on 792 pairs).

**Why `t = 4..14` and `L ∈ [0, cap86 t]` is the right range, not a truncation.** (a) `t = 4..14` is round
27's verified range and the range every owning theorem assumes via `(ht : 4 ≤ t)`. (b) `L ≤ cap86 t` loses
nothing, checked per class per `t`: for `N/b3/B` the clause's own upper bound **is** `cap86 t` (asserted
`hi == cap86 t` on all 11 `t`), for `W/b2/A_m-1` it is strictly below (`2b+m-1 < 25t-3+m`), so each
solution set is **finite and inside the window** — a complete enumeration (`L ≥ 0` follows from the
clauses: `k ∈ {2,3}`, `o ≥ 0` ⇒ `L ≥ 2b > 0`). (c) A state above `cap86 t` has no legal colour (`hleg`)
and is not BFS-reachable, so it could never witness a class; and an exact-arithmetic scan `t = 4..40`
(no BFS) finds empty-t = `[4]` for both, so the gap is a one-off, not a recurring one.

**Mechanism — one cause, not two coincidences.** The offset window offers `m86 t + 1` candidate offsets to
`N/b3/B` and `m86 t` to `W/b2/A_m-1`, so the counts are `(m86 t + 1)//2` and `m86 t//2`, and **both
vanish exactly when `m86 t = 0`** — at `t = 4` and no other `t ≥ 4` (checked to `t = 200`). At `t = 4`
`N` keeps the single offset `o = t = 4`, which fails its parity atom (`(4+4) % 2 = 0`, the atom needs
`1`), while `W` keeps the empty interval `[0, m86 t - 1] = [0, -1]`. So `t = 5` is forced by arithmetic,
not search order, and `m86`'s staircase (`2*((t-1)/2) - 2`) is the single root cause of both.

## 3. THIRD_PATH: the `phi86` advance re-derived from the `.lean` text (72/72, TIER: EVIDENCE)

Round 28 confirmed each triple four ways. This lane adds a **fifth code path sharing no code with those**:
instead of round-28's hand-written Python translations, definition bodies are extracted from the source
and parsed into an AST (`Impl A`) — `a86, b86, m86, cap86, k86, o86, X86, c86, phi86` from the prefix
module, `u34, lamPQ, succPQ` from `Structural34Q1.lean`, `turn, Direction.left, Direction.right` from
`LangtonsAnt.lean`. That covers 9-branch `if … ≤ … then … else` chains, `match` arms, `.ctor` literals,
`s.1`/`s.2` projections and `d.left` access; `Int` `/` is Euclidean like Lean 4 (asserted against
truncating division on every non-negative numerator, i.e. the whole `t ≥ 4` range). Per triple:

    (L', d') = succPQ (a86 t) (b86 t) (L, d) c   and   phi86 t L' - phi86 t L == u34 (turn c d)

**`THIRD_PATH = 72/72`**, zero failures; every advance is a unit vector, so the claim is not vacuous.
Cross-checks (all 0 mismatches):

| cross-check | surface | result |
|:--|:--|:--|
| `A == B` | round-28's hand-coded chain (`range(1,7)` loop, not a chain) | 0 on the window (**2 513** pts), on `t=2..20 × L=0..cap+4` (**5 405** pts), and on `L=-40..-1` |
| `A == C` | closed form `(8o-8m-1-b·j, k-9o+9m-2+a·j)`, band `k = L div b` (no chain), run index `j` by threshold counting with the `k ≤ 1` exception | 0 on both sweeps; also reproduces the anchor `phi86 t (cap86 t) = (0,0)` |
| `A` vs `succ` | parsed `succPQ` vs round-28's `succ`, every `(t,L,d,c)` (**20 104** comparisons) | 0 |
| `A` vs tables / band | parsed `u34` vs `U`, parsed `turn` vs `TURN` (8 cases); identity `k86 t L == L div b86 t` on `L ≥ 0` | 0, and true on all window points — *why* `C` is a legitimate re-derivation |

**Teeth (source-mutation controls; a cross-check that cannot fail is decoration):**

| mutation of the source text | effect |
|:--|:--|
| `X86`: `m86 t + 1 + 3 * t` → `… + 4 * t` | **297** window points disagree with round 28 |
| `c86`: `+ 5 * a86 t` → `+ 6 * a86 t` | **297** |
| `k86`: `L ≤ 16 * t - 3` → `L ≤ 16 * t - 2` | **11** |
| `m86`: trailing `- 2` → `- 3` | **2 513** |
| `u34`: `.east => (1,0)` → `(1,1)` | THIRD_PATH fails on **19/72** rows |
| `turn`: `d.left` → `d.right` | THIRD_PATH fails on **18/72** rows |

**Honest scope.** It re-derives the `phi86` half of confirmation 4; it does **not** re-derive the
`pred90`-membership half, and does not re-parse the 72 clauses (round 28 cross-validated that against
round-27's independent parser — not re-litigated). It shows the advance survives being computed **from**
the source bytes rather than from a transcription **of** them.

## 4. Provenance: every input, diffed mechanically (TIER: EVIDENCE)

`(path, mtime, md5-8, lines, theorems)` for every `.lean` file read, diffed against the md5 records in
`research/F8_ROUND28.md` (those tokens are transcribed into the script **and** asserted to occur
literally there, so a typo fails a self-test instead of silently resetting a baseline):

```
path                                                 mtime     lines  thms  case md5-8     status
CaseI86SeventeenthFamilyPrefix.lean                  00:07:28    862    35    12 59fb4027  FIRST-RECORDED
CaseI90SeventeenthFamilyExtend.lean                  01:08:09    984    26    12 e784eed1  UNCHANGED
CaseI91SeventeenthFamilyClasses.lean                 03:34:59   2352    60    49 9a347010  UNCHANGED
CaseI91bSeventeenthFamilyClassesTail.lean            03:29:39    551    11    11 2ed100ba  UNCHANGED
CaseI92SeventeenthFamilyWitness.lean                 03:54:27    166     9     9 d292fdd7  FIRST-RECORDED
CaseI93SecondFamilyWitness.lean                      07:54:39    169     9     9 a0959dd6  FIRST-RECORDED
LangtonsAnt.lean                                     21:56:38    287    13     0 d8967292  FIRST-RECORDED
Structural34Q1.lean                                  00:18:05   1014    40     0 1d63e1b4  FIRST-RECORDED
CHANGED files: 0   FIRST-RECORDED: 5   UNCHANGED: 3
`def pred90` block: md5 83b231d5a2d694541a623ebdd2d19d47 (round-28 record: same) -> IDENTICAL
```

* **0 `CHANGED`**: every input round 28 measured is byte-identical today, including the 8 614-byte `def
  pred90` block, so round 28's core claim survives by construction. `FIRST-RECORDED` is **not** a claim
  of newness: `scratch-codex/` is untracked, so mtime + md5 + re-parse are the only age evidence, and the
  label means "no earlier record covers this file". `theorems`/`case` are recomputed each run (60 head,
  11 tail, 26 in `CaseI90` of which 12 `case90_*`), making theorem-count drift visible here.

**Kernel witnesses that appeared, and what they do and do not change.** Two modules now declare concrete
`∃` witnesses and **both declare exactly the triple this census chose** (matched mechanically:
`case9X_<group>_inhabited` → owner `case91_<group>` → row). *TIER: EVIDENCE* for the matching; the
kernel content is the other files' claim:

```
CaseI92 OK  case92_E_b1_r1_{inhabited,class_witness}  (4, 35, false) -> E/b1/r1#0   MATCH
CaseI93 OK  case93_N_b3_B_{inhabited,class_witness}  (5, 123, true) -> N/b3/B#18   MATCH
kernel-inhabited classes on today's bytes: 2/72 ['E/b1/r1#0', 'N/b3/B#18']
```

`CaseI93` (lane P7) landed **during** this round; this lane treats it as optional input and reports
`ABSENT`/`PARSE_FAILED` as a clean state. Its witness is the same `t = 5, L = 123, c = true` row derived
here independently, and its prose derivation (`o = 6`, `(6+5) % 2 = 1`, successor `(79, .west)`) matches
`o = 6`, `L' = 79` here. Corroboration of 2 rows — **not** a closure of the other 70; this lane does not
verify the `.olean`/`#print axioms` logs.

## 5. TIER: EVIDENCE counts (so a PASS cannot be mis-read as a closure)

```
inventory rows            =  72   (window + hleg are cap86-derived)
t = 5 census rows         =  22   (closed form + brute scan, both cap86-clipped)
third-path rows           =  72   (the claim is BFS-free; the selection is not)
provenance rows           =   8
TIER: EVIDENCE TOTAL      = 174 reported rows, 100% marked
```

`cap86` is BFS-derived (round 27's measured largest `H` admitting a level potential, re-derived per `t`
here, T9 11/11). The *definition* of `phi86` is kernel text; its *advance* on these 72 rows is evidence.

## 6. SELFTEST_PASS, corruption control, determinism (TIER: EVIDENCE)

* **`SELFTEST_PASS = 199/199`** = round-28's suite **re-run verbatim** on today's bytes (83/83, via the
  unmodified `fam17_witness_census_round28.self_test`) + **116 new** assertions, all run before any table
  is printed; a failure raises instead of printing a table. Two new ones are positive controls on this
  lane's own mechanisms: a perturbed baseline hash must report `CHANGED` for exactly that file, and a
  perturbed witness triple must be caught as a mismatch.
* **Corruption control `CAUGHT = 284/284`**: every atom of every one of the 72 clauses negated one at a
  time; each must flip that atom, leave every other atom's value alone, and stop the clause firing — 0
  blind spots.
* **Determinism:** two consecutive runs are **byte-identical** (`cmp` clean, 312 lines); the only clock is
  the opt-in `--timing` line, off by default. Runtime ≈ 2.2–4.3 s depending on load (stdlib only, no `lake`, no Lean).

## 7. What this census still cannot see

1. **`cap86` is not proved** — it is the largest `H` admitting a level potential, found by a measured
   upward scan on `t = 4..14`; a proof needs the drift/step lemma (`case91_step_open`), still open.
2. **Reachability is BFS up to a cap, not over all `L`** — the closure lives inside `0 ≤ L ≤ cap86 t`, so
   a state outside that box is not *shown* unreachable; only the two §2 clauses are complete.
3. **72 witnesses do not imply 72 non-vacuity proofs** — two classes have a kernel `∃`, the other 70 have
   evidence only; a class can be INHABITED here while its bundle is unproved in the kernel.
4. **`pred90`'s exactness is a finite-range empirical fact** (`t = 4..14`): no declared state is
   unreachable and every reachable state is declared — 11 values of `t`, not a theorem for all `t`.
5. **`t = 5` is not canonical** — the census picks the lexicographically smallest `(t, L, c)`, so "70
   classes first appear at `t = 4`" is about that ordering, not family structure; beyond `t = 40` nothing
   is examined at all.
6. **The third path checks a claim, not the closure** — it says nothing about `pred90` completeness or the
   assembly obligations, and its mutation controls bound what a *typo* could hide: an
   incorrect-but-self-consistent potential would pass all three implementations.
7. **Exactness is per-clause, and the provenance is not tamper-proof** — `solve_L` is exact only because
   each atom is linear in `L` at fixed `t` (a future `L*L` or `L/k` atom would break interval+parity, and
   `parse_atom` refuses such atoms today); and `scratch-codex/` is untracked, so the evidence is
   mtime + md5 + re-parse — md5 is a change detector, not a commitment. `CHANGED` catches drift, not
   malice.
8. **Other lanes' files are read, not owned** — `CaseI92`/`CaseI93` may be rewritten at any moment; absence
   or parse failure is a reported state, and only declared triples are asserted against the census.
9. **Nothing here is kernel-checked** — no `∃`, no `decide`, no `omega`, no `.olean`: a spreadsheet.

## 8. Files, and how to re-run

Written: `scripts/fam17_witness_census_round29.py` (new, stdlib only, md5 in the reply) and this note.
Read-only: `scripts/fam17_witness_census_round28.py` (imported, unmodified, `4f86e20f`), `research/F8_ROUND28.md`.

```
cd /root/langtonsant
python3 scripts/fam17_witness_census_round29.py            # full report (~2.2-4.3 s)
python3 scripts/fam17_witness_census_round29.py --quiet     # aggregates + diffs only
python3 scripts/fam17_witness_census_round29.py --selftest-only | --readonly-check | --timing
```
Two-run byte-identity: run twice into `a.txt` / `b.txt` and `cmp a.txt b.txt`.
