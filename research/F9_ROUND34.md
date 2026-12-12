FILE=scripts/fam_census_round34.py LANE=F9 md5=c4a84b3bd6d3aee5d74d23fedcc582b0
FAM19_TMIN=5 (EXTRAPOLATION) FAM19_TMIN_published=3 (MEASUREMENT)
EMPTY_T_ALL_Z={3,4} EMPTY_T_ge4={4} SELFTEST_PASS=95/95

# Round 34 / lane F9 — family-19 q=9 window, a third `cutFree` route, and a live control

**TIER: EVIDENCE — external exact computation, not a theorem.**
Nothing below is a Lean theorem, nothing entered the trust base, and **no
`.lean` file was written, compiled, modified or invoked** by this lane. No
`.olean` was read, no `lake build`, no `#print axioms`. This lane owns exactly
two files: `scripts/fam_census_round34.py` and this note. No other repository
file was touched (`git` was not run; probes ran in `/tmp` and in memory only).

Run it:

```
cd /root/langtonsant
python3 scripts/fam_census_round34.py --all           # full report + self-tests
python3 scripts/fam_census_round34.py --selftest      # summary only
python3 scripts/fam_census_round34.py --selftest-only # same (alias)
python3 scripts/fam_census_round34.py --quiet         # summary only
```

Final observed result (this gate):

```
assertions: 95 PASS / 95 total  (positive 75/75, negative controls 20/20)
SELFTEST_PASS=95/95
AXIS M96: MATCH
AXIS CUTFREE3: MATCH
AXIS LIVENESS: MATCH
TIER: EVIDENCE.  Nothing here enters the Lean trust base.
```

`SELFTEST_PASS=<passed>/<total>` where the denominator is **P+N = 95** (not
`pos_pass`) — the round-30/32 formatting trap, correct here.

Two consecutive `--all` runs are **byte-identical**: `cmp` clean, both
`md5 59445d67ddd2edf8f9469e6b603ce7b0`, RC `0`, wall time ≈ 10–17 s.
Failure path verified in memory (never by editing the repo file): forcing
`EXPECT[15] = 22017` gives `SELFTEST_PASS=92/95`, `AXIS CUTFREE3: ***
DISAGREEMENT ***`, `EXIT=1`.

---

## 0. Answers in one screen

| # | question | measured answer | status |
| :-- | :--- | :--- | :--- |
| 1 | `m96` zero set on **all integers** (`[-2000,2000]`) | **`{3, 4}`** | MEASUREMENT |
| 1 | `m96` zero set on `t ∈ [3,200]` | **`{3, 4}`** | MEASUREMENT |
| 1 | `m96` zero set on `t ∈ [4,200]` (`4 ≤ t`) | **`{4}`** — `t = 4` the unique kill | MEASUREMENT |
| 1 | `FAM19_TMIN` (full q=9 table) | **`5`** | **EXTRAPOLATION** |
| 1 | `FAM19_TMIN` (the 12 published band-1 clauses) | **`3`** (nothing in the prefix is ever empty) | MEASUREMENT |
| 2 | `cutFreeList 5 L`, `L = 6..16`, via the **A298 criterion** | **48, 96, 172, 344, 688, 1376, 2752, 5504, 11008, 22016, 44032** — 11/11 **MATCH** | MATCH |
| 2 | `L ≥ 8` ratio `count(L+1)/count(L)` | **exactly 2** on all 8 adjacent pairs; unique break `L = 7` | MATCH |
| 3 | liveness control, family 19 (`t ∈ [4,200]`, 1,605,944 tests) | `inc_plus_one` **394**, `mag_b_1` **802,184**, `band_shift1` **394**, `band12` **762,784** — all `0 < diff < total` | LIVE |
| 3 | dead controls (kept, printed) | `reverse_turn` **0** (dead), `inc_zero` **1,605,944** (saturated) | disclosed |

---

## 1. Axis 1 — family 19 (`q = 9`): the `m96` window mechanism

`m96` is read from `scratch-codex/persist-d/CaseI96Family18Assembly.lean:99`:

```
m96   (t : Int) : Int := 2 * ((t - 1) / 2) - 2
a96   (t : Int) : Int := 11 * t - 1
b96   (t : Int) : Int := 10 * t - 1
cap96 (t : Int) : Int := 31 * t - 3 + m96 t
k96   (t L : Int) : Int := if L ≤ 10*t-2 then 0 else if L ≤ 20*t-3 then 1
                           else if L ≤ 30*t-4 then 2 else 3
```

`/` is **Lean `Int` Euclidean division**, implemented explicitly (`ediv`) and
cross-checked against a separately compiled evaluator of the same AST.

### 1.1 The zero set, on three ranges (the round-31 `m86` lesson replayed)

```
m96 t, t = 1..8              : [-2, -2, 0, 0, 2, 2, 4, 4]
zero set, all integers       : [3, 4]      (scanned over [-2000, 2000])
zero set, t in [3, 200]      : [3, 4]
zero set, t in [4, 200]      : [4]
zero set, t in [5, 200]      : []
```

Reason, not enumeration: `2 * ((t-1)/2) - 2 = 0 ⟺ (t-1)/2 = 1`, and Euclidean
division by 2 gives quotient 1 exactly on `1 ≤ (t-1)/2 < 2`… in the integer
form `(t-1)/2 = 1 ⟺ 2 ≤ t-1 ≤ 3 ⟺ t ∈ {3,4}`.

**So the answer to the Lead's question is exactly the round-31 situation:**

* **on all of `ℤ` the zero set is `{3, 4}`**, not `{4}`;
* **`t = 4` is the unique kill only under the standing hypothesis `4 ≤ t`**;
* the zero at `t = 3` is **spurious** and is killed by the hypothesis — the
  same shape as `m86` (and `m84`, and `m95`, which is *literally the same
  function*: `m96 t − m95 t = 0` at every `t ∈ [3,200]`, asserted).

`m96` also re-verifies, by measurement over the whole window:

* `m96 t = 2 * ((t-1)/2 - 1)` (the `m96_even` statement) on all integers;
* `0 ≤ m96 t` for `t ≥ 4` (`m96_nonneg`);
* `m96 t ≤ t - 3` for `t ≥ 4` (`m96_le`);
* `m96` is monotone non-decreasing on `[-2000, 2000]`;
* the low-run window `0 ≤ o ≤ m96 t + 1` has width `m96 t + 2`, i.e.
  `[2, 2, 4, 4, 6]` at `t = 3,4,5,6,7`;
* `cap96 t = 31t - 3 + m96 t` at every `t ∈ [4,200]`, and
  `cap96 t = 31t - 3` **only at `t = 4`** (where the depth term vanishes),
  `cap96 4 = 121`, `cap96 5 = 154`.

### 1.2 `FAM19_TMIN = 5`, and why it is an EXTRAPOLATION

The label was decided by a **measurement of the clause table**, not by taste.
`pred96` is built from twelve `Bool` clauses (`clauseE/W/N/S_b1_r*`,
`CaseI96…:276–310`), and **all twelve carry the guard `k96 t L = 1`** plus an
offset window `j·t ≤ o ≤ m96 t + 1 + j·t` — i.e. every published clause lives
in **band 1**. The module says so itself:

> “The three runs per heading are exactly the 12 classes closed by
> `case96_*` below. The full BFS-verified table for q = 9 is TODO.”
> “this module counts clauses, it does not claim closure”

Scanning each parsed clause over its own band-1 slice, for every `t`:

```
horizons where some published clause is EMPTY, t in [3, 200] : {}
horizons where some published clause is EMPTY, t in [4, 200] : {}
(family 18, same scan, t in [3, 200]                       : {})
full-slice fallbacks needed (witness search failed)        : 0
```

(A horizon is reported empty only after a full scan of the slice; a single
witness `L` is enough to report non-empty, and the witness search is derived
from the clause's own constants, so the verdict never rests on the candidate
list. `fallbacks = 0` means every non-emptiness verdict has an actual witness.)

Structurally: the window `j·t ≤ o ≤ m96 t + 1 + j·t` has `m96 t + 2` offsets,
non-empty iff `m96 t ≥ −2` — true for **every** `t ≥ 1`. So **no published
band-1 clause can be killed by `m96 4 = 0`**, and the published prefix forces
no `t`-exclusion at all (its own minimum is the standing `t = 4`, i.e. `3` if
the hypothesis is dropped).

The `t = 4` kill can only come from a clause whose ceiling is `m96 t + c` with
`c ≤ −1` (empty exactly when `m96 t = 0`). Measured ceiling sensitivity:

```
ceiling shift c : -2  -1   0   1   2
first t with a positive window : 5   5   3   3   3
```

(`c = 0` is *not* enough: at `t = 4` the window degenerates to the single
offset `o = j·t`, size 1, non-empty. `c ≤ −1` forces `t ≥ 5`.)

So:

* **`FAM19_TMIN = 5`** — the horizon the **full** q=9 table is forced to by
  `m96 4 = 0` — is an **EXTRAPOLATION**. Its shape is inherited from family
  17/18 (rounds 31–33), where the `t = 4` casualties live in the bands 2/3
  runs `o ≤ m86 t − 1` and `o ∈ [t, t + m86 t]`. **Those clauses do not exist
  in the family-19 file**, so nothing in the tree licenses the sentence
  “family 19 has a class that needs `t = 5`”.
* **`FAM19_TMIN = 3`** (the published twelve, `t ≥ 3`, empty window size 0) is
  a **MEASUREMENT**.

Both numbers are printed every run, each with its label.

---

## 2. Axis 2 — a *third* independent route to the `cutFree` numerals

Round 31/33 counted `cutFreeList 5 L` by the four-equation `A219.MatchAt` on
the four-row transport (`a296_toBlock`, row replicated four times). That code
does not exist in this file. The route here is **A298's uniform criterion**,
read from `scratch-codex/persist-a-width/A298CutFreeMatchCriterion.lean`
(`a298_matchAt_uniform_iff`, kernel-proved there with `decide`-free arguments):

```
MatchAt k (p,p,p,p)  ⟺  p.ev.length = k  ∧  p.od.length = k
                        ∧  cnt p.ev = cnt p.od  ∧  cnt p.ev + cnt p.od = k
```

with `p = a298_evOdRow w` (even/odd index split) and the half-width-`k`
prefix `A234.pref`. `cutFreeBelow 5` = *no* match for `1 ≤ k < 5`. Per
`a298_cutFreeBelow_five_iff` only `k = 2` and `k = 4` need be queried; **this
file does not assume that — it measures it** (see the dead/live ledger below).

```
    L   enumerated   expected   verdict
     6          48         48   MATCH
     7          96         96   MATCH
     8         172        172   MATCH
     9         344        344   MATCH
    10         688        688   MATCH
    11        1376       1376   MATCH
    12        2752       2752   MATCH
    13        5504       5504   MATCH
    14       11008      11008   MATCH
    15       22016      22016   MATCH
    16       44032      44032   MATCH
```

**11/11 rows MATCH** against the commissioned list
`48, 96, 172, 344, 688, 1376, 2752, 5504, 11008, 22016, 44032`.

Ratio layer: `count(L+1)/count(L) = 2` as an exact `Fraction` for **every**
adjacent pair `L = 8..15`, `2·96 = 192 ≠ 172`, and `L = 7 → 8` is the
**unique** non-doubling step on `6..16`. Second, non-enumerative path:

```
L ≥ 8 : 2^L − 2^(L-2) − 20·2^(L-8)   ->  172, 344, …, 44032   (agrees)
L = 6,7: 2^L − 2^(L-2)               ->  48, 96               (agrees)
```

Two further consistency measurements:

* the four-field criterion and a structurally different **half-split** form
  (`cnt ev[:k] = cnt od[:k] = k/2` for even `k`) agree on every word of
  `L = 6..9` and every even `k ∈ {0,2,4,6,8}`;
* **odd widths `1,3,5,7,9` never match**, on every word of `L = 6..10` — which
  is exactly the fact that lets `k = 2,4` suffice.

Variant ledger (dead and live mutants, printed not hidden):

| variant | `L=6` | `L=8` | `L=10` | `L=16` | verdict |
| :--- | ---: | ---: | ---: | ---: | :--- |
| **criterion `k ∈ {2,4}`** | **48** | **172** | **688** | **44032** | the result |
| `k = 2` only | 48 | 192 | 768 | 49152 | LIVE (drops the `k=4` arm) |
| `k = 4` only | 64 | 220 | 880 | 56320 | LIVE (drops the `k=2` arm) |
| `k ∈ {1,2,3,4}` | 48 | 172 | 688 | 44032 | **DEAD** (odd `k` impossible) |
| `k ∈ {1..8}` | 48 | 172 | 688 | **39340** | **DEAD for `L ≤ 10`**, **LIVE at `L = 16`** (captured difference **4692**: the width-6/8 arms need `od.length ≥ 6`, i.e. `L ≥ 12` / `L ≥ 16`) |
| inverted gate (“some `k` matches”) | 16 | 84 | 336 | 21504 | LIVE |
| `n = 3` at `L = 8` | | 192 | | | LIVE |
| `n = 4` at `L = 8` | | 192 | | | LIVE |
| `n = 6` at `L = 8` | | **172** | | | **DEAD**: `k = 5` is width-impossible |

`172 = 256 − 64 − 36 + 16` is visible in that table: `k2_only = 192` (i.e. the
64 `k=2`-matching words dropped), `inverted = 84 = 64 + 36 − 16`.

Honest disclosure on independence: the implementation was written from the
A298 criterion, and the four-equation `MatchAt` transport of rounds 31/33
appears nowhere in this file. But the brief also required reading
`fam_census_round33.py` (this lane's own predecessor), so this is an
independent **route**, not an independently **blind** author. What is claimed
is only what is checked: a different criterion, a different code path, row-by-row
agreement with the commissioned numerals and with the closed form.

---

## 3. Axis 3 — a liveness control that changes the counted object

### 3.1 Baseline (re-measured, `t ∈ [4,200]`)

| family | `k` | slice size | band-1 states | tests | successors still in band 1 |
| :--- | :--- | :--- | ---: | ---: | ---: |
| 18 (`q=8`) | `k95` | `9t−1` | 180,649 | 1,445,192 | **0** |
| 19 (`q=9`) | `k96` | `10t−1` | 200,743 | 1,605,944 | **0** |
| both | | | 381,392 | **3,051,136** | **0** |

Slice sizes are asserted to be exactly `b` at every `t` (so the census is not
a thin subset), every `t` contributes a non-empty slice, and the mechanism is
arithmetic: band `k` is `[k·b, (k+1)·b − 1]` of width `b`, while both step
magnitudes are `≥ b` (`a = b + t`), so `L ± b` and `L ± a` always leave band 1.

### 3.2 The ledger — including the controls that stayed dead

`captured` = number of `(t, L, heading, colour)` tests whose verdict differs
from the baseline. The baseline verdict is uniformly “no loop”, so a control's
captured count equals its own hit count; liveness is therefore the requirement
`0 < hits < total` (and saturation is explicitly *not* accepted as liveness).

```
family 19 (1,605,944 tests, t in [4,200], baseline hits 0)
  control          hits      total   captured  label
  reverse_turn          0    1605944          0  DEAD (0 hits, 0 captured differences)
  inc_zero        1605944    1605944    1605944  SATURATED (all-or-nothing)
  inc_plus_one        394    1605944        394  LIVE-PARTIAL
  mag_b_1          802184    1605944     802184  LIVE-PARTIAL
  band_shift1         394    1605944        394  LIVE-PARTIAL
  band12           762784    1605944     762784  LIVE-PARTIAL

family 18 (1,445,192 tests, t in [4,200], baseline hits 0)
  reverse_turn          0    1445192          0  DEAD
  inc_zero        1445192    1445192    1445192  SATURATED
  inc_plus_one        394    1445192        394  LIVE-PARTIAL
  mag_b_1          721808    1445192     721808  LIVE-PARTIAL   <- round-33's published 721808: MATCH
  band_shift1         394    1445192        394  LIVE-PARTIAL
  band12           682408    1445192     682408  LIVE-PARTIAL
```

What each control changes:

* `inc_plus_one` — every successor increment shifted by `+1`
  (`(a,b,−a,−b) ↦ (a+1,b+1,1−a,1−b)`): the `1−b` arm lands on the band-1
  **lower edge** `L = b` from `L = 20t−3`, i.e. exactly two hits per `t`
  (`394 = 2 × 197`).
* `mag_b_1` — round 33's magnitude mutant `(b, 1, −b, −1)`, now also run on
  family 18, where it **reproduces that lane's published 721,808 exactly**
  (an end-to-end cross-lane check of the census construction).
* `band_shift1` — **the counted object changes**: the target set becomes the
  band-1 window translated by one level (`{L−1 : L ∈ band 1}`).
* `band12` — **the counted object changes**: the target becomes
  `band 1 ∪ band 2` (the `+b` arm then counts).

**Dead-control ledger, kept on purpose (not deleted, not rewritten):**

* `reverse_turn` (`turn(c,d) ↦ turn(!c,d)`): **0 hits in both families.** The
  round-32/33 Lead proposal is dead here and this lane says so again rather
  than dressing it up: `turn(c,·)` is a bijection of the four headings for
  each colour, so reversing it only permutes the eight `(colour, heading)`
  pairs. The multiset of successor increments
  `{+a,+a,+b,+b,−a,−a,−b,−b}` is invariant, hence the count is invariant at
  `0`. **A control that cannot move is not evidence that the test is live.**
* `inc_zero` (increments all `0`): 1,605,944 hits of 1,605,944 — the
  **saturated** polarity. It shows the counter runs, but says nothing about
  grading a near-miss, so it is not counted as a liveness proof either.

Four controls therefore sit strictly between the two degenerate polarities,
and the captured counts are **not all the same** (394 / 802,184 / 394 /
762,784 — three distinct values), so it is not one control printed four times.

---

## 4. Axis ledger — what Lean has proved, what only this tool measured

Kernel-proved elsewhere (re-derived here, not trusted):

| statement | Lean source |
| :--- | :--- |
| `MatchAt k (p,p,p,p) ⟺ (lengths = k) ∧ cnt-equal ∧ cnt-sum = k` | A298 `a298_matchAt_uniform_iff` |
| odd `k` never matches uniformly | A298 `a298_matchAt_uniform_odd_impossible` |
| cut-free below 5 ⟺ no uniform match at `k = 2` or `k = 4` | A298 `a298_cutFreeBelow_five_iff` |
| `(a296_cutFreeList 5 6).length = 48` | A298 `a298_L6_all_constraints`, A297 |
| `172` at `L = 8`, `688` at `L = 10` | A297, A296 |
| `172·2^(L−8)` for all `L ≥ 8` | A301 (`a301_cutFree_count_general`), A303 |
| `m96 ≥ 0`, `m96 ≤ t−3`, `m96` even, for `t ≥ 4` | CaseI96 `m96_nonneg` / `m96_le` / `m96_even` |
| the 12 band-1 single-step classes (per-clause `case96_*`) | CaseI96 `case96_E/W/N/S_b1_r*` |
| `pred96` has 12 clauses (**a count, not a completeness claim**) | CaseI96 `pred96_clause_count` |

EVIDENCE only — no Lean theorem in the tree states these, and this lane does
not promote them:

* the `m96` zero set on all of `ℤ` = `{3,4}` (and the `t = 4`-only reading
  under `4 ≤ t`) — **the arithmetic is trivial, the *labelling* is the point**;
* `m96 t − m95 t = 0` on `[3,200]` (so the family-18 and family-19 depth
  functions coincide, measured here, not asserted in Lean);
* **no published family-19 clause is empty at any `t ∈ [3,200]`** — the
  measurement that demotes `FAM19_TMIN = 5` to EXTRAPOLATION;
* the ceiling-shift sensitivity table (`c ≤ −1 ⟹ t ≥ 5`);
* `cutFreeList 5 L` for `L = 9, 11…16` as *enumerated data points* (the
  all-`L ≥ 8` law is proved; these numerals were never counted in Lean);
* the whole liveness/deadness ledger of §3, including the reproduction of
  round 33's `721,808`.

---

## 5. What this does **NOT** claim (NOT-CLAIMED list)

1. **No proof.** Finite enumeration corroborates or refutes; it cannot prove.
   Nothing here is a Lean theorem; nothing entered the trust base.
2. **No Lean correctness judgement.** No `.lean` was compiled, no `.olean`
   read, no `lake build`, no `#print axioms`. This lane only reports that the
   literal source TEXT behaves as described under an independent Python reader.
3. **`t > 200` is untouched.** Every window here is `t ∈ [3,200]` (census:
   `[4,200]`). Nothing is claimed about `t > 200`, and nothing is claimed
   about `t ≤ 0` beyond the `[-2000, 2000]` zero scan (`{3,4}`), which is a
   measurement, not a `∀ t : ℤ` theorem.
4. **`cap96` is BFS/表 evidence, not a proved bound.** `cap96 t = 31t − 3 +
   m96 t` is parsed and printed here, but *no verdict in this file depends on
   the cap window*: the `cap` around a family is a search horizon supplied by
   other lanes, not something this census proves or improves.
5. **The family-19 clause table may be incomplete.** `pred96` is a **band-1
   prefix** of 12 clauses; the module itself says the full BFS-verified q=9
   table is TODO. So `FAM19_TMIN = 5` rests on clause *shapes* (bands 0/2/3)
   that are not in the file — hence EXTRAPOLATION. If those clauses land with
   a different ceiling convention (`m96 t`, `m96 t − 1`, …), TMIN can move
   between `4` and `5`; the sensitivity table in §1.2 says exactly which
   convention gives which answer.
6. **The census is not a Lean theorem.** “0 band-1 self-loops for `t ∈
   [4,200]`” is a finite measurement of 3,051,136 transitions. The general
   `∀ t ≥ 4` statement (the P7 target `CaseI97BandOneNoSelfLoop`-style
   deliverable) is not what this file is.
7. **`m96 3 = 0` is real and unexplained-away.** It is spurious only in the
   sense that the standing hypothesis `4 ≤ t` excludes it. If anyone drops
   that hypothesis, family 19 has **two** kills, `t = 3` and `t = 4`.
8. **Axis 2 covers one transport.** `a296_toBlock` (one row replicated four
   times) only. A richer word→block map — the one a genuine `C < 2` counting
   law would need — is untouched; these numerals do **not** witness `C < 2`:
   they witness the density `43/64` at `L = 8` and a per-word growth rate of
   exactly `2`, which is what forces `C = 2` for this transport.
9. **Axis 3 does not model the ant on a board.** The band census is a random
   walk on the *level graph* (`succPQ`), not the ant's trajectory. It says the
   level-graph step cannot return to band 1; it says nothing about board
   geometry, colours, or reachability of those states.
10. **Axes from round 33 (`rUsedUpTo` ladder, A303 ratio layer) are not
    re-run.** They remain that lane's evidence; nothing here re-confirms or
    contradicts them, except the family-18 `721,808` reproduction in §3.2.
11. **Dead controls are kept, not hidden.** `reverse_turn = 0` and the
    saturated `inc_zero` are printed in every run on purpose.
12. **Files.** Exactly `scripts/fam_census_round34.py` and this note were
    created. No `.lean`, no `.olean`, no build artifact, no `git` command; the
    mutation probe used to prove the failure path was applied **in memory**
    (`import` + monkeypatch), never by editing a repository file.

---

## 6. Self-test inventory — `SELFTEST_PASS=95/95`

**75 positive / 20 negative-control** assertions. The positives include:
verbatim source attestations of `turn`, `Direction.left/right`, `lamPQ`,
`succPQ`, `a95…k95`, `a96…o96`, all 12 family-18 and all 12 family-19 clause
defs, the four clause lists and `pred95`/`pred96`; the compiled-evaluator vs
AST-interpreter agreement; the eight-entry `turn` table; the `lamPQ`
`(+p,+q,−p,−q)` table; the `m96` zero sets on three ranges; `m96_even/nonneg/le`
re-measured; the `m96 − m95 = 0` identity; `cap96` closed form; clause
non-emptiness (with witness-bound checks); `FAM19_TMIN` in both readings; the
ceiling sensitivity; each of the eleven `cutFree` lengths individually plus
both closed forms and the ratio/break laws; the half-split cross-check; odd-width
impossibility; the four live controls; the family-18 `721,808` reproduction;
and the three axis verdicts.

The 20 negative controls each assert that a *wrong* variant genuinely fails:
`{3,4} ≠ {4}` for the all-integer zero set; `t = 3` survives without the
hypothesis; `FAM19_TMIN ≠ 4`; the `t = 4` kill does not reach a band-1 clause;
`cap96 ≠ 31t−3` except at `t = 4`; `k2_only`, `k4_only`, inverted gate, `n=3`,
`n=4` all differ from 172; `22016 ≠ 22017`, `44032 ≠ 44033`; `2·96 ≠ 172`;
`reverse_turn` is dead (0 hits, 0 captured); `inc_zero` is saturated; no live
control saturates; a 39-level slice is not one level; the expression reader
rejects `1 +`, `if`, `(1, 2`, `1 + + 2`, `1 2 )`, `* 3`, `&& 1`; and `&&`
binds looser than `≤` (so parsed clauses are not silently regrouped).
