FILE=scripts/fam_census_round36.py LANE=F9 md5=429c89b45b48fbb7a29fddcef7dcb7f5 lines=1958
SELFTEST_PASS=68/68 (POS 47 / NEG 21)  RC=0  RUNS_BYTE_IDENTICAL=yes (cmp clean, all.log md5 80223cc3eaea0e5191a0d00cd2a82a5a)
FAM19_MIN_T_BAND23=5  FAM19_MIN_T_FULL=5  FAM19_MIN_T_GEOMETRY_ONLY=4  EMPTY_AT_T5=0  EMPTY_AT_T4=2 (N_b3_B, W_b2)
CLAUSES_PARSED=88  BAND1=40  NONBAND1=48  BAND2=24  BAND3=4  BAND0=20  (brief's `band23==48` = bands 0+2+3)
CUTFREE5_L0..20=1,2,4,8,12,24,48,96,172,344,688,1376,2752,5504,11008,22016,44032,88064,176128,352256,704512
CUTFREE8_L0..12=1,2,4,8,12,24,48,96,172,344,688,1376,2576

# Round 36 / lane F9 — family-19 `min_t`: rebuilt from the source text, then attacked by two unrelated engines

**TIER: EVIDENCE — external exact computation, not a theorem.**

Nothing below is a Lean theorem, nothing entered the trust base, and **no
`.lean` file was written, compiled, modified or invoked** by this lane: no
`lake build`, no `#print axioms`, no `.olean` read, no `SingleBlackEarly` /
`SingleBlackFull` touched. This lane owns exactly these files:

* `scripts/fam_census_round36.py`
* `research/F9_ROUND36.md` (this note)
* `research/gate-logs-2026-12-10-round36/fam_census_round36.{all,all2,selftest,selftest2}.log`
  and `…/fam_census_round36.md5`

`fam_census_round3[0-5].py` and `scripts/gate_round3*.py` were **not modified**
and were **not imported**: this lane shares no code with them (independent
reader, independent engines). `CaseI98`/`CaseI99` (lanes P7/P5 of rounds 34/35)
and `A304` are opened **for reading only**.

Run it:

```
cd /root/langtonsant
python3 scripts/fam_census_round36.py --all        # full report, then self-tests
python3 scripts/fam_census_round36.py --selftest   # summary only
```

Observed:

```
assertions: 68 PASS / 68 total  (positive 47/47, negative controls 21/21)
SELFTEST_PASS=68/68
FAM19_MIN_T_BAND23=5  FAM19_MIN_T_FULL=5  FAM19_MIN_T_GEOM=4
EMPTY_AT_T5=0  EMPTY_AT_T4=2
AXIS PARSE88 / MINT / GEOMETRY / CUTFREE4 / LIVENESS : MATCH (5/5)
TIER: EVIDENCE.  Nothing here enters the Lean trust base.
```

Two consecutive `--all` runs and two consecutive `--selftest` runs are
**byte-identical** (`cmp` clean; see §7).

---

## 0. Answers in one screen

| # | question | measured answer | status |
| :-- | :--- | :--- | :--- |
| 1 | was the 88-clause table rebuilt by **parsing**, not transcribing? | **yes** — 11 definition atoms + 88 `def clause*` bodies + 5 list bodies parsed from the two `.lean` files by a reader written here | EXACT PARSE |
| 1 | `len == 88`, `band1 == 40`? | **88 / 40** | asserted |
| 1 | the brief's `band23 == 48`? | **48 is the NON-BAND-1 count.** Bands 2+3 are **28** (24+4); band 0 supplies the other **20** | corrected, loudly |
| 2 | `min_t_band23` (bands 2+3, 28 clauses), `t ∈ [4,200]` | **5** | exact (analytic engine) |
| 2 | `min_t_full` (all 88) | **5**; `min_t_band1 = 4`, `min_t_band0 = 4` | exact |
| 2 | `min_t` from **geometry alone** (band cuts + `cap98` + the 8 steps) | **4** — geometry does **not** produce 5 | exact, and it is the point |
| 2 | which window bound is geometry-DERIVED? | band 3's upper `o ≤ t+m` **=** `cap98 − (30t−3)` at **197/197** t; band 0/2's lower `o ≥ 0` = band edge; band 3's lower `t` = `+a` image of band 2's `o = 0` | DERIVED |
| 2 | which window bound is NOT derivable? | band 2's upper `o ≤ m−1` is strictly inside **both** geometric ceilings (`10t−2` band edge, `a+m` cap) at every t | **EXTRAPOLATION** |
| 3 | 4-cell matrix over the 48 non-band-1 clauses `(empty@4, empty@5)` | **(0,0) 46 · (1,0) 2 · (0,1) 0 · (1,1) 0**; bands 2+3 alone: **26 / 2 / 0 / 0** | MEASUREMENT |
| 3 | clauses still EMPTY at `t = 5` | **0 — NONE.** Nothing refutes `min_t = 5` | MEASUREMENT |
| 4 | `\|cutFree 5 L\|`, `L = 0..20`, fourth route (column/ones DP) | `1,2,4,8,12,24,48,96,172,344,688,1376,2752,5504,11008,22016,44032,88064,176128,352256,704512` — 21/21 MATCH with `2^L`, `12·2^(L−4)`, `172·2^(L−8)` | MATCH |
| 4 | `\|cutFree 8 L\|`, `L = 0..12` (numbers only, P3's third-party cross-check) | `1,2,4,8,12,24,48,96,172,344,688,1376,`**`2576`** | reported, no verdict |
| 4 | relation between the two columns | identical for `L ≤ 11` (no width-6/8 prefix is readable below `L = 12`); **first difference at `L = 12`: 2576 vs 2752** | MEASUREMENT |
| 5 | liveness controls | **5 LIVE** (2 change `min_t`, 3 change counts) + **3 DEAD**, each labelled | LIVE / DEAD |
| + | `m98 t ≥ 2` ⟺ `t ≥ 5` | **exactly**; `m98 3 = m98 4 = 0`, `m98 5 = 2` | EXACT ARITHMETIC |

**One-line verdict.** `min_t = 5` is **not refuted** by this lane: it is
reproduced by an independently written parser and two independent decision
procedures, and the arithmetic behind it (`m98 t ≥ 2 ⟺ t ≥ 5`) is exact. But
the lane also measures **where `5` comes from**: it comes from the band-2
offset window `o ≤ m − 1`, a bound that the family-19 bandwidth/cap geometry
does **not** produce. **`min_t = 5` is therefore CONFIRMED conditional on the
extrapolated windows, and remains an EXTRAPOLATION at the level of the table.**
It is not pushed back, and it is not promoted.

---

## 1. Deliverable 1 — the 88 clauses, rebuilt by parsing

### 1.1 What was parsed (the eleven definition atoms)

The brief asks for the eleven atoms explicitly. They are, and the file prints
each one's body next to its source file:

| # | atom | source | body as parsed |
| :-: | :-- | :-- | :-- |
| 1 | `a98` | `persist-d/CaseI98Family19ClauseTable.lean` | `11 * t - 1` |
| 2 | `b98` | same | `10 * t - 1` |
| 3 | `m98` | same | `2 * ((t - 1) / 2) - 2` |
| 4 | `cap98` | same | `31 * t - 3 + m98 t` |
| 5 | `k98` | same | `if L ≤ 10*t-2 then 0 else if L ≤ 20*t-3 then 1 else if L ≤ 30*t-4 then 2 else 3` |
| 6 | `a99` | `persist-d/CaseI99Family19Q9ClauseTable.lean` | `11 * t - 1` |
| 7 | `b99` | same | `10 * t - 1` |
| 8 | `m99` | same | `2 * ((t - 1) / 2) - 2` |
| 9 | `cap99` | same | `31 * t - 3 + m99 t` |
| 10 | `k99` | same | the same four-arm band chain |
| 11 | `lamPQ` | `persist-d/Structural34Q1.lean` | `.north => q`, `.east => p`, `.south => -q`, `.west => -p` |

Parsed **auxiliaries** (checked, deliberately *not* counted in the eleven):
`Direction.left` = `{N→W, E→N, S→E, W→S}`, `Direction.right` =
`{N→E, E→S, S→W, W→N}`, `turn` = `if black then d.left else d.right`, and
`succPQ` = `(s.1 + lamPQ p q (turn c s.2), turn c s.2)` (body text only; this
lane models the level walk directly from `lamPQ` + `turn`).

Reader discipline: a purpose-built tokenizer + recursive-descent reader over
integer literals, names, `+ − * / %`, unary `-`, juxtaposition application
(`m98 t`, `k99 t L`), the right-nested `if … then … else` chain, and the
`decide (A ∧ B ∧ …)` predicate layer with `≤` / `=` / `<` / `≠`. Anything
outside that subset raises `ReadError` — a body the reader cannot read is a
loud failure, never a silent guess (two NEG assertions cover exactly this).
Lean's `Int` semantics are implemented explicitly: `a / b = floor(a/b)` and
`a % b ≥ 0` for a positive divisor (the only division in the parsed atoms is
`(t − 1) / 2` on `t ≥ 4`).

### 1.2 The counts, asserted

```
clauses parsed           88
per heading x band       E{1:9, 2:10, 3:2}  N{1:11, 2:10, 3:2}
                         W{0:10, 1:10, 2:1}  S{0:10, 1:10, 2:3}
per band                 {0:20, 1:40, 2:24, 3:4}
band 1                   40                        <- brief item 1
bands 2 + 3              28
non-band-1               48   <- this is what the brief calls "band23"
```

**A correction, stated plainly.** The brief's assertion `band23 == 48` is
checked as *non-band-1 == 48* and is **true in that reading only**. Bands 2 and
3 contain **28** clauses (24 + 4); band 0 contains the other **20**. The
script asserts both numbers and prints the correction, and one NEG assertion
records that `bands2+3 == 28 ≠ 48`. Every table below is therefore given
**twice**: once over the 48 non-band-1 clauses (the brief's literal count) and
once over the 28 band-2/3 clauses (the brief's literal object).

Three further structural assertions: (i) the band tag in each clause *name*
equals the band that appears in its own `k99 t L = b` conjunct, for all 88;
(ii) the four `*Clauses99` list bodies concatenate to exactly the 88 clauses in
file order; (iii) `allClauseFuns99` lists the same 88 in the same order.

### 1.3 The clause model (what "parsed" produces)

Each clause is reduced to a structured record — never to a hand-copied string:

```
band      : the value b in the unique `k99 t L = b` conjunct
lo, hi    : the offset window, recognised STRUCTURALLY (`o` on either side of
            each `<=`, with o = L − band*(10t−1)); the two `_eq` clauses
            (clauseN_b1_eq, clauseS_b2_eq) pin `o` to one point instead
par_expr  : the inner expression of the unique `X % 2 = p` conjunct
par_val   : p
conj      : the verbatim conjunct list, kept for the pointwise route
```

86 of the 88 clauses carry a parity conjunct; the 2 `_eq` clauses carry none
(they are single-point windows). This is asserted, not assumed.

---

## 2. Deliverable 2 — two engines that are not the clause evaluator

### 2.1 Engine A — route 1, pointwise predicate evaluation

`clause_holds(c, t, L)` evaluates every conjunct of the parsed predicate with
`env = {t, L}`. Inhabitedness is decided by scanning the band-`k` level
interval (extended by `12t + 8`, an explicit superset whose adequacy is itself
asserted at `t = 4, 5, 50, 200`). This route is the "naive" one: it evaluates
exactly what the source says.

It is run on `t ∈ [4,40] ∪ {50,100,150,199,200}` (42 values) — **3696
clause×t comparisons**, and it returns the *smallest witness level* too.

### 2.2 Engine B — route 2, closed-form window + parity arithmetic

`clause_inhabited_analytic(c, t)` never looks at `L` at all. It:

1. evaluates the window endpoints `lo, hi` as integers;
2. clips the window by the band condition `k98 t L = band` — which is an
   **interval** condition, so the clip is closed-form (`[lo, hi] ∩ [band_lo −
   band·b, band_hi − band·b]`), not a scan;
3. evaluates the parity expression at `L0 = band·b + lo` and `L0 + 1`, and
   **attests 2-periodicity** by a third evaluation at `L0 + 2` (rejecting
   otherwise);
4. decides non-emptiness by the exact rule: a window of ≥ 2 consecutive
   offsets realises both parity classes; a window of 1 offset realises only its
   own class; a window of ≤ 0 offsets is empty.

That rule is the *whole* mathematical content of "`min_t = 5`", so it is worth
stating: at `t = 4`, `m98 4 = 0`, so band 2's window is `[0, −1]` (0 offsets)
and band 3's is `[4, 4]` (1 offset with `(4+4) % 2 = 0 ≠ 1`). At `t ≥ 5`,
`m98 t ≥ 2`, so band 2's window has `m ≥ 2` offsets and band 3's has `m+1 ≥ 3`
— both contain both parity classes.

**Route 1 vs route 2: 3696 comparisons, 0 disagreements, 0 witness
mismatches.** (Witness agreement is the sharper test: the two routes compute
the smallest witness by completely different means.)

### 2.3 Engine C — the geometry engine (bandwidth data only)

Built only from `a98, b98, q = 9, cap98, k98` and the eight step increments
`±a, ±b` (from `lamPQ ∘ turn`, both parsed):

* band intervals from the parsed cut chain: `band 0 = (−∞, 10t−2]`,
  `band 1 = (10t−2, 20t−3]`, `band 2 = (20t−3, 30t−4]`, `band 3 = (30t−4, ∞)`;
* envelope `E_k(t) = band_k ∩ [0, cap98(t)]`, offsets `o = L − k·b`;
* the eight increments, and for each: does the step leave the envelope?

Result: **`min_t_geometry_only = 4`** — every band is non-empty from `t = 4`
on. Geometry alone does **not** give 5. That is the useful negative.

### 2.4 The DERIVED / EXTRAPOLATION ledger (printed by `--all`)

DERIVED by this lane, exactly, from the parsed atoms alone:

* **D1** `m98 t = 2·((t−1)/2) − 2`, hence `m98 t ≥ 2 ⟺ t ≥ 5`, and
  `m98 3 = m98 4 = 0`, `m98 5 = 2`. This is the entire arithmetic content of
  the threshold.
* **D2** band 3's upper window bound is exactly the cap envelope:
  `cap98(t) − (30t−3) = t + m98 t` at **197/197** `t ∈ [4,200]`.
  Band 0's and band 2's lower bound `0` is the band edge.
* **D3** band 3's lower bound `t` is the `+a` image of band 2's `o = 0`
  (`2b + 0 + a = 3b + t`, checked at `t = 4,5,6,7`), i.e. forced once band 2's
  window is granted.
* **D4** the window/parity rule of §2.2 (≥ 2 offsets ⟹ both classes).

EXTRAPOLATION — inherited by this lane, **not** derived by it:

* **E1** the band-2 window `[0, m−1]` itself. Its upper endpoint is **strictly
  inside both geometric ceilings** at every `t` (`m−1` vs `10t−2` band edge
  and `a+m` cap: `−1 | 38 | 43`, `1 | 48 | 56`, `1 | 58 | 67`, `3 | 68 | 80`,
  `3 | 78 | 91`). No bandwidth or cap argument produces it, and it is the
  single bound `min_t = 5` hangs on.
* **E2** that the published 88 clauses are family 19's reachable-offset sets at
  all: `CaseI99` states its own table is a *mechanical* `q = 7 → q = 9`
  extrapolation of `pred90`.
* **E3** `cap98 = 31t−3+m`, which `CaseI98` itself labels BFS-derived evidence;
  G4 below shows it cannot even be a per-step invariant.
* **E4** `t > 200`, `L > 20`, `n ∉ {5,8}`, `band ∉ {0,1,2,3}` — UNVERIFIED.

### 2.5 Geometry measurements (G1)–(G6)

| tag | measurement | value |
| :-- | :--- | :--- |
| G1 | `cap98(t) − (10t−1)·3 == t + m98 t` | **197 / 197** t ⟹ DERIVED |
| G2 | band 2's `m−1` vs band edge `10t−2` and cap `a+m` | strictly inside at **197 / 197** t ⟹ EXTRAPOLATION |
| G4 | eight steps from a **band-2** level that exceed `cap98` | **0 / 1576** trials |
| G4 | eight steps from a **band-3** level that exceed `cap98` | **788 / 1576** = exactly the four upward trials (`+a`, `+b` × two colours) at every t |
| G5 | `2b + 0 + a == 3b + t` | `(4,121,121) (5,152,152) (6,183,183) (7,214,214)` |
| G6 | `−b`: band 3's `[t, t+m]` → band 2 offsets `[t, t+m]`, inside band 2's `[0, m−1]`? | **NO at 197 / 197** t |
| G6 | `+a`: band 2's `[0, m−1]` → band 3 offsets `[t, t+m−1]`, inside band 3's `[t, t+m]`? | **YES at 197 / 197** t |

Two readings of G4/G6 that matter, both measured rather than asserted:

* `cap98` is a bound on **reachable levels**, not a per-step invariant — from
  band 3 the walk necessarily steps above it in both upward directions. So the
  cap cannot be used as "the region the walk cannot leave" in a kernel
  argument; it can only be used as a bound on where states *occur*.
* The window pair `(W2, W3)` is **not closed** under `−b`: a `−b` step from
  band 3 lands at band-2 offsets `[t, t+m]`, entirely outside `W2 = [0, m−1]`.
  So the published set is not the exact image of itself — it is an
  **over-approximation** in that direction (harmless for an upper-bound use,
  fatal for a completeness claim). This is the first structural reason to
  distrust the table's *completeness*, and it costs nothing to the soundness
  direction the Lean lanes use.

---

## 3. Deliverable 3 — the 4-cell matrix (`t = 4` empty?, `t = 5` empty?)

Over the **48 non-band-1** clauses:

```
(0,0) inhabited at both t=4 and t=5 : 46
(1,0) EMPTY at t=4, inhabited at t=5 :  2      <- clauseN_b3_B, clauseW_b2
(0,1) inhabited at t=4, EMPTY at t=5 :  0
(1,1) empty at both                  :  0
```

Over the **28 band-2/3** clauses: `26 / 2 / 0 / 0`.

**Clauses still EMPTY at `t = 5`: 0 — NONE.** (This is printed as a counted
line, `*** clauses still EMPTY at t = 5: NONE (count 0) ***`, and asserted.)
So this lane finds **no evidence against `min_t = 5`**; what it finds is
evidence about *why* 5 and not 4.

The two `(1,0)` clauses, with their windows:

| clause | band | window at t=4 | why empty at t=4 | window at t=5 | witness |
| :-- | :-: | :-- | :-- | :-- | :-- |
| `clauseW_b2` | 2 | `[0, m−1] = [0, −1]` | 0 offsets | `[0, 1]` | `L = 99` (o = 1) |
| `clauseN_b3_B` | 3 | `[t, t+m] = [4, 4]` | 1 offset, `(4+4)%2 = 0 ≠ 1` | `[5, 7]` | `L = 153` (o = 6) |

Both `t = 5` witnesses agree with the values `CaseI99` proves in the kernel
(`⟨5, 99⟩`, `⟨5, 153⟩`) — a cross-check of the *numbers*, not of the table.

The full 48-line table (and the 28-line band-2/3 sub-table) is printed by
`--all` with per-clause `t=4` / `t=5` witnesses; e.g. the band-1-style
`t = 4` witnesses of the *published* band-1 clauses come out as
`E_b1_r1 → 43, E_b1_r2 → 47, …, N_b1_r4 → 55`, identical to `CaseI98`'s
`decide` inhabitants, which is the self-check the brief asked for if a
hand-transcription had been used.

Empty-clause census by `t`: `t=3 → 2`, `t=4 → 2`, `t=5 → 0`, `t=6 → 0`.
(`t = 3` is the un-guarded horizon: `m98 3 = 0` too, so the "`min_t = 3`"
reading is refuted here as well — the same two clauses are empty.)

---

## 4. Deliverable 4 — a fourth `cutFree` route, and the `n = 8` column

### 4.1 The DP (independent of enumeration)

Transport re-read for reference (A296/A232/A219): a word `c₀c₁…` becomes the
block `(r,r,r,r)` with `r = (ev, od) = (c₀c₂c₄…, c₁c₃c₅…)`; `CutFreeBelow n`
asks that no width-`k` prefix with `1 ≤ k < n` be matched. For four **identical**
rows, A219's `MatchAt k` collapses to `ones(ev[:k]) = ones(od[:k]) = k/2`, so a
match is visible at **complete columns only** and is permanent.

DP state: `(columns completed, ones in ev, ones in od)` with the counts capped
at `n−1`; two transitions per bit; a transition is **rejected** when it
completes a matched column `k ≤ n−1`. Accepted paths at length `L` = `|cutFree n L|`.
This is a genuine two-transition-per-bit automaton (state count ≤
`(n)·(n)²·2 = 1024` at `n = 8`), not a word enumeration, and not the 8-bit
prefix-class DP of round 35 (that one keys on the prefix *contents*; this one
keys on column counts).

### 4.2 `|cutFree 5 L|`, `L = 0..20`

```
L :  0   1   2   3    4    5    6    7     8     9     10    11    12     13
    1   2   4   8   12   24   48   96   172   344   688  1376  2752   5504
L : 14     15     16     17      18      19      20
  11008  22016  44032  88064  176128  352256  704512
```

21/21 MATCH with the published closed forms (`2^L` for `L ≤ 3`,
`12·2^(L−4)` for `4 ≤ L ≤ 7`, `172·2^(L−8)` for `L ≥ 8`), and 17/17 MATCH with
a from-scratch brute force on `L ≤ 16`. The A304 checkpoints reproduce:
`L = 6 → 48`, `L = 7 → 96`, `L = 8 → 172`.

### 4.3 `|cutFree 8 L|`, `L = 0..12` — numbers only (P3's third-party cross-check)

```
L :  0   1   2   3    4    5    6    7     8     9    10    11     12
    1   2   4   8   12   24   48   96   172   344   688  1376   2576
```

13/13 MATCH with brute force. **No verdict is offered** on P3's obstruction;
the only remark this lane makes is factual and cheap: the `n = 8` and `n = 5`
columns are *identical for every `L ≤ 11`* (no width-6 or width-8 prefix is
readable below `L = 12`) and **first differ at `L = 12`: 2576 vs 2752**. So any
`n = 8` obstruction that is claimed below `L = 12` would be an `n = 5`
statement in disguise, and any claim at `L = 12` must survive the ratio
`2576/4096 = 0.62890625` rather than `2752/4096 = 0.671875`.

---

## 5. Deliverable 5 — liveness controls

Eight controls on the band-2/3 census (`t ∈ [4,200]`, 28 clauses); a control is
`LIVE` iff it moves `min_t` or one of the counts `n@4`, `n@5`, `witnesses`.

| control | min_t | n@4 | n@5 | witnesses | verdict | what changed |
| :-- | :-: | :-: | :-: | --: | :-- | :-- |
| baseline | 5 | 26 | 28 | 5514 | BASE | — |
| `b2_hi_minus1` | **7** | 24 | 27 | 5510 | **LIVE** | band 2 `o ≤ m−1` → `o ≤ m−2` |
| `b2_hi_plus2` | 5 | **27** | 28 | 5515 | **LIVE** | band 2 `o ≤ m−1` → `o ≤ m+1` |
| `b3_hi_plus1` | 5 | **27** | 28 | 5515 | **LIVE** | band 3 `o ≤ t+m` → `o ≤ t+m+1` |
| `b3_hi_minus1` | 5 | **24** | 28 | 5512 | **LIVE** | band 3 `o ≤ t+m` → `o ≤ t+m−1` |
| `b3_lo_minus1` | 5 | **27** | 28 | 5515 | **LIVE** | band 3 `t ≤ o` → `t−1 ≤ o` |
| `b3_parity_flip` | 5 | 26 | 28 | 5514 | DEAD | `p → 1−p` on **both** band-3 clauses |
| `b3_as_band2` | 5 | 26 | 28 | 5514 | DEAD | band 3 relabelled as band 2 |
| `identity_relabel` | 5 | 26 | 28 | 5514 | DEAD | the same objects, new tags |

Five LIVE, three DEAD, every DEAD one labelled. The DEADs are the interesting
part and are *not* deleted:

* `b3_parity_flip` is dead because the two band-3 clauses already carry
  **opposite** targets (`E_b3_B: p = 0`, `N_b3_B: p = 1`), so flipping both is
  an exact relabelling of the same set. Reading: **the parity label alone does
  not move `min_t`; the window does.**
* `b3_as_band2` is dead because band 2 geometrically admits the same offsets at
  these windows (`o = 4` sits inside `[0, 10t−2]`), so the band *label* is not
  load-bearing at the offsets that decide the threshold.
* `identity_relabel` is the methodological control: it must be dead, and it is.

And one assertion that is a result in itself: **no single window-endpoint
control drops `min_t` below 5**. Widening band 3 alone leaves `min_t = 5`
because `W_b2` still blocks `t = 4`; widening band 2 alone leaves `min_t = 5`
because `N_b3_B` still blocks it. So the threshold is the **maximum** of the
two bands' first-inhabited `t`, and a perturbation of one band is not enough
to refute it — a refutation would have to move both.

---

## 6. What this does **NOT** claim

* **Not a theorem.** Everything here is external exact computation. `TIER:
  EVIDENCE — external exact computation, not a theorem.` No `.lean` was
  compiled/imported/modified; no `.olean` was read; no Lean *result* is used as
  an input. `CaseI99` is used only as source *text to parse*.
* **Family 19 is not proved** and enters no family ledger. Nothing here
  licenses counting family 19 as done.
* **`min_t = 5` is not upgraded to a theorem.** This lane confirms it under the
  published windows and shows the windows are not geometry-derived. It does not
  push it back to 4 (no clause is empty at 5) and it does not promote it.
* **The 88-clause table is not verified as complete or as reachable.** §2.5 G6
  measures a concrete sense in which it is not closed, i.e. it over-approximates
  in the `−b` direction.
* **UNVERIFIED here:** every `t > 200`; every `L > 20` for `cutFree 5` and every
  `L > 12` for `cutFree 8`; every `n ∉ {5,8}`; every band outside `{0,1,2,3}`;
  every family other than 19. `cap98`'s value is used as published evidence and
  is explicitly *not* a theorem; G4 shows it cannot be a per-step invariant.
* **DEAD / SATURATED controls are reported, not hidden**, and are not counted as
  liveness passes.

---

## 7. Reproducibility

```
<command>: python3 scripts/fam_census_round36.py --all        <rc>: 0
<command>: python3 scripts/fam_census_round36.py --all        <rc>: 0
<md5>: 80223cc3eaea0e5191a0d00cd2a82a5a   259 lines   (both runs)
<command>: cmp run1 run2                                      <rc>: 0  -> byte-identical

<command>: python3 scripts/fam_census_round36.py --selftest   <rc>: 0
<command>: python3 scripts/fam_census_round36.py --selftest   <rc>: 0
<md5>: 0275bbb68c0d8ba1806932f2e47e9a02    12 lines   (both runs)
<command>: cmp run1 run2                                      <rc>: 0  -> byte-identical
```

```
429c89b45b48fbb7a29fddcef7dcb7f5  scripts/fam_census_round36.py                (1958 lines)
80223cc3eaea0e5191a0d00cd2a82a5a  …/fam_census_round36.all.log                 (259 lines)
80223cc3eaea0e5191a0d00cd2a82a5a  …/fam_census_round36.all2.log                (259 lines)
0275bbb68c0d8ba1806932f2e47e9a02  …/fam_census_round36.selftest.log            ( 12 lines)
0275bbb68c0d8ba1806932f2e47e9a02  …/fam_census_round36.selftest2.log           ( 12 lines)
```

Determinism: no clock, no randomness, no `hash()`-dependent ordering, no set
iteration in any printed order, no environment reads. Inputs are hashed
(`md5` = change detector, not authenticity): `LangtonsAnt.lean d89672…`,
`Structural34Q1 1d63e1…`, `CaseI98 4b604c…`, `CaseI99 6781571f…` (identical to
the round-35 archive's record), `A304 a3c912…`, `A232 cee0fa…`, `A219 f8b104…`,
`A296 356e00…`. A changed input md5 means every number here must be re-measured.
Round-36 lane deliverables (P1–P7) are deliberately **not** hashed: their bytes
move while this lane runs.

---

## 8. Self-test inventory — `SELFTEST_PASS=68/68` (47 POS, 21 NEG)

Positive (47) — grouped:

* parse (15): 88 clauses; band1 = 40; non-band-1 = 48; bands 2/3 = 28 and band
  0 = 20; name-tag = predicate-band for all 88; the four list bodies and
  `allClauseFuns99` reproduce file order; 86 parity + 2 `_eq`; the eleven atoms;
  `a98/b98/m98/cap98` values at `t = 4..12`; the parsed cut chain; band-from-cuts
  = band-from-`k98`; the four `lamPQ` arms; `m98 4/5` and `cap98 4/5`.
* `min_t` (7): `min_t_band23 = 5`; `min_t_full = min_t_nonband1 = 5`;
  `min_t_band1 = min_t_band0 = 4`; exactly two clauses empty at `t=4`;
  **zero** empty at `t=5`; a clean threshold at `t=6`; `m98 t ≥ 2` for all
  `t ≥ 5`.
* matrix (2): 46/2/0/0 over 48; 26/2/0/0 over 28.
* geometry (8): `min_t_geometry_only = 4`; G1 197/197; G4 exactly the four
  upward trials; G6 `−b` outside at 197/197; G6 `+a` inside at 197/197;
  route-1/route-2 agreement incl. witnesses; the superset attestation; and the
  comparison is the **full product** `3696 == 88 × 42`.
* `cutFree` (7): closed-form 21/21; the A304 checkpoints; brute force `n=5`
  `L ≤ 16`; brute force `n=8` `L ≤ 12`; monotonicity of the reported `n=8`
  numbers; `n=8 ≡ n=5` for `L ≤ 11` and a first difference at `L = 12`.
* controls (8): five LIVE; the three DEAD labels; the two band-3 endpoint
  gains; `b2_hi_minus1 → 7` while `b2_hi_plus2` gains a `t=4` witness;
  `b3_hi_minus1` loses two; **no single endpoint control drops `min_t` below
  5**; the parity-symmetry and band-relabel degeneracies.

Negative (21) — the ones that keep the positives honest (the list is the
ledger verbatim, in emission order):

1. `N_b3_B` at `t = 4` is empty for a *reason*: window `[4,4]`, `(4+4) % 2 = 0 ≠ 1`.
2. `W_b2` at `t = 4` is empty for a *reason*: window `[0,−1]`, i.e. no integer.
3. `t = 3` is empty for both clauses too, so the published "`min_t = 3`" reading
   cannot be right for the full table.
4. `m98` is not naively monotone (`m98 5 = m98 6 = 2`), so `min_t = 5` cannot be
   read off a monotonicity slogan.
5. the geometry engine's 4 ≠ 5: a sloppy geometry-only reading under-reports.
6. `|cutFree 5 8|` is neither `2^8` nor `3·2^6`.
7. `2·96 ≠ 172` — the doubling break at `L = 7→8` is real.
8. `|cutFree 8 12| = 2576 ≠ 2752 = 172·2^4`.
9. the reader rejects `1 +`, `if`, `(1, 2`, `1 + + 2`, `* 3`, `L -`, `""`.
10. precedence / Euclidean semantics: `1+2*3 = 7`, `-2*3 = -6`, `(-3)/2 = -2`,
    `(-3)%2 = 1`.
11. `N_b3_B` has no witness at `t = 4` anywhere in its band (scan `L = 117..121`).
12. on a **one-offset** window the parity class alone decides: `N_b3_B` at
    `t = 4` is empty with `p = 1` and **inhabited** with `p = 0` — the same
    window, only the target changed.
13. `identity_relabel` is DEAD: the harness does not invent differences.
14. a DEAD control is not counted as a liveness pass (5 live / 3 dead).
15. the horizon is not silently extended: `t > 200` is reported UNVERIFIED.
16. the scan superset `12t + 8` really dominates every published offset upper
    bound at `t = 4, 5, 50, 200`.
17. the brief's `band23 == 48` is **not** the bands-2+3 count (28); 48 is
    non-band-1, and band 0 supplies the other 20.
18. G2: `m−1 < min(10t−2, a+m)` at every `t`, so band 2's upper bound is not
    derivable from bandwidth or cap.
19. the DP is not a relabelled `2^L`: `|cutFree 8 12| = 2576` is far below 4096
    and below `|cutFree 5 12| = 2752`.
20. the analytic engine **rejects** a parity expression of period 4 — the closed
    form's only legality condition is actually checked, not assumed.
21. no clause's window is empty for **all** `t ∈ [4,200]` (a never-firing clause
    would be a parser failure).

---

## 9. Cross-lane notes (read-only; nothing here compiled their code)

* **P5 (round 35, `CaseI99`)** — this lane reproduces its two-empty-clause
  finding and both `t = 5` witnesses (`⟨5,99⟩`, `⟨5,153⟩`), and reproduces the
  `t = 4` witness offsets of the band-1 clauses (`43/47/51/55/…`). It also
  measures that the *completeness* claim cannot hold: G6 gives a concrete
  non-closure. That is a caution about the table, not a disagreement about its
  numbers.
* **P5 (round 36, kernel band-2/3 sweep)** — this lane did not read its code or
  its results. If the sweep finds a reachable band-2/3 state outside the
  published windows, §2.5 G6 predicts where it will be: at band-2 offsets in
  `[t, t+m]` reached by a `−b` step from band 3.
* **P3 (round 36, `n = 8` obstruction)** — §4.3 reports the `n = 8` column as
  numbers only, with the one factual remark that `n = 8` and `n = 5` coincide
  below `L = 12`.
* **P7 (round 36, family 18)** — nothing here uses or checks family 18.
