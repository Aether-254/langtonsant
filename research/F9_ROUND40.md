# Round 40 / lane F9 — A315/A316 prediction adjudication, Front-C cross-check, family-18/20/21 clause arithmetic

**TIER: EVIDENCE — external exact computation. NOT a theorem. Nothing on this page enters the Lean trust base.**

This lane wrote **no** `.lean` file, ran **no** `lake build` and compiled **nothing**.
Every Lean input is opened as **text only** (`open(..., "r")`) and parsed; no
`.olean` was opened or read; `SingleBlackEarly` / `SingleBlackFull` were not
touched. This lane owns exactly two files:

* `scripts/fam_census_round40.py`
* `research/F9_ROUND40.md` (this note)

`scripts/fam_census_round3[0-9].py` were **not** modified, **not** imported and
**not** copied by this lane. (Observation, not a claim of authorship: during this
session the file `scripts/fam_census_round39.py` changed on disk from md5
`f6dd7ec6466df539f6695290c77a01db` to `fc2593d1f68f9802a49940b8f19e946c`
(mtime 2026-12-10 20:53:32). Lane F9 issued no write to that path; every number
below is recomputed by the round-40 script, which does not read round 39 at all.)

---

## 0. Files, hashes, exact commands

| path | md5 | lines |
| :--- | :--- | --: |
| `scripts/fam_census_round40.py` | `4a3157f5b6491c7804fb472885241574` | 1999 |
| `research/F9_ROUND40.md` | self-hash line at the end (a file cannot contain its own full-file md5) | see the last line |

Run commands (all from `/root/langtonsant`), observed exit codes:

```
cd /root/langtonsant
python3 scripts/fam_census_round40.py --all        # exit 0, full report + controls
python3 scripts/fam_census_round40.py --selftest   # exit 0, controls only
python3 scripts/fam_census_round40.py --quiet      # exit 0, verdicts only
python3 scripts/fam_census_round40.py              # exit 0, summary
md5sum scripts/fam_census_round40.py research/F9_ROUND40.md
wc -l  scripts/fam_census_round40.py research/F9_ROUND40.md
```

Two consecutive `--all` runs are **byte-identical** (`cmp` clean); two
consecutive `--selftest` runs likewise. No clock, no randomness, no unordered
iteration in any printed order.

Key lines printed by `--all`:

```
  A316 parsed: (10, 16, 39340) (bare def : Prop) ; kernel point (10, 10, 688) ; L=16 witness bits '1111111100000000'
  TWO-ROUTE RESULTS (three routes agree):
    |cutFree 8 13|  = 5152   (A315 predicts 5152)
    |cutFree 8 14|  = 10304   (A315 predicts 10304)
    |cutFree 10 16| = 39340   (A316 records 39340)
    control width n=5: |cutFree 5 12| = 2752
    n = 10 shares the n = 8 window below L = 16; at L = 16 the width-8 gate kills 1876 words (41216 -> 39340)
```

and the closing block:

```
  AXES 23/23 MATCH
  positive 27/27   negative 5/5   ASSERTIONS=32/32 (positive + negative, axes not concatenated)
  CAUGHT=16/16
...
SELFTEST_PASS=32/32 (positive 27/27, negative 5/5)
ASSERTIONS=32/32 (positive 27/27, negative 5/5)
AXES=23/23 MATCH
CAUGHT=16/16
DISAGREEMENT_COUNT=0
TIER: EVIDENCE.  Nothing here enters the Lean trust base.
```

---

## 1. Job 1 — adjudicating the two kernel predictions

### 1.1 The reading (pattern-checked against the source text)

The census is the `A296` object: `a296_cutFreeList n L` = all length-`L` words
`w` with `a296_cutFreeBelowDec n w = true`, transported by
`a296_toBlock w = (r, r, r, r)` with `r = (ev, od)` the even/odd-index bits.
The width-`k` prefix test is the four literal `A219.MatchAt` equations on four
distinct row copies, after the `A234.pref` truncation:

```
Width k r  :=  r.ev.length = k ∧ r.od.length = k
MatchAt k B0 B1 B2 B3  :=  Width k B0 ∧ Width k B1 ∧ Width k B2 ∧ Width k B3
                            ∧ B0.ones = k + B3.sgn
                            ∧ B1.ones = k + B2.sgn
                            ∧ B2.ones = k − B0.sgn
                            ∧ B3.ones = k − B1.sgn
```

with `ones r = cnt r.ev + cnt r.od` and `sgn r = cnt r.od − cnt r.ev`.
`A298`'s and `A311`'s uniform-match criterion, the `a296_evOd`/`a296_toBlock`
definitions, the `CutFreeBelow` quantifier and the four `MatchAt` equations are
each checked as normalized substrings of their own source files (15/15 patterns,
axis `SEMANTICS`).

### 1.2 Two disjoint routes (plus a third arbiter)

* **Route A — direct word evaluation.** Enumerate all `2^L` words; for every
  `k = 1 .. n−1` build the four prefix rows and evaluate the four literal
  equations above with exact integer arithmetic. No criterion is assumed.
  Measured on the enumerated domain: **odd widths never match** (0 hits at
  `(8,13)`, `(8,14)`, `(10,16)` over every word), and every `Width`-failure is
  counted explicitly (`n=5: 264`, `n=8: 14253`, `n=10: 136423`).
* **Route B — segment/column DP.** Never builds a word and never calls
  `MatchAt`. Only even widths can match; for the nested boundary list
  `2,4,…,k_max ≤ L//2` the DP state is the pair of **deviations**
  `(#1s(ev[:k_i]) − k_i/2, #1s(od[:k_i]) − k_i/2)`. A segment of `s` columns
  between boundaries contributes `C(s,u)·C(s,v)` bit patterns; a transition
  landing on `(0,0)` at a boundary is a match and is dropped. Bits after the
  last boundary are free (`4` per column, times `2` for the odd `L` trailing
  even bit). This is a different decomposition from round 39's per-column
  `(a,b)` DP: it compresses columns into boundary-to-boundary transfer blocks.
* **Route C — closed form (arbiter).** For a nonempty set `S` of live even
  widths, `|A_S| = (Π_j C(dk_j, dk_j/2))^2 · 2^(L − 2·max S)`, and
  `|cutFree| = Σ_{S ⊆ live} (−1)^|S| |A_S|`. No enumeration.

### 1.3 The table (all three routes agree point by point)

```
  n = 5
    L            0      1      2      3      4      5      6      7      8      9     10     11     12     13     14     15
    A lite       1      2      4      8     12     24     48     96    172    344    688   1376   2752   5504  11008  22016
    B DP         1      2      4      8     12     24     48     96    172    344    688   1376   2752   5504  11008  22016
    C form       1      2      4      8     12     24     48     96    172    344    688   1376   2752   5504  11008  22016
  n = 8
    L            0      1      2      3      4      5      6      7      8      9     10     11     12     13     14     15
    A lite       1      2      4      8     12     24     48     96    172    344    688   1376   2576   5152  10304  20608
    B DP         1      2      4      8     12     24     48     96    172    344    688   1376   2576   5152  10304  20608
    C form       1      2      4      8     12     24     48     96    172    344    688   1376   2576   5152  10304  20608
  n = 10
    L            0      1      2      3      4      5      6      7      8      9     10     11     12     13     14     15     16
    A lite       1      2      4      8     12     24     48     96    172    344    688   1376   2576   5152  10304  20608  39340
    B DP         1      2      4      8     12     24     48     96    172    344    688   1376   2576   5152  10304  20608  39340
    C form       1      2      4      8     12     24     48     96    172    344    688   1376   2576   5152  10304  20608  39340
```

The `n = 8` head reproduces the accepted ladder `1,2,4,8,12,24,48,96,172,344,
688,1376,2576` and the `A310` gated numerals `172/344/688/1376/2576` are parsed
out of `A310CutFreeEightTwelveRepair.lean` and compared with route A
(axis `A310_GATED`). The `n = 5` column independently reproduces
`172·2^(L−8)` for `L ≥ 8`.

### 1.4 A315's recurrence, parsed and audited at every `L`

`parse_a315` reads the source text (not a hand transcription):

```
def a315_correction (L : Nat) : Nat :=
  if L = 3 then 4 else if L = 7 then 20 else if L = 11 then 176 else 0
def a315_rec : Nat → Nat
  | 0 => 1
  | L + 1 => 2 * a315_rec L - a315_correction L
```

Parsed result: `base = 1`, `coef = 2`, corrections `{(3,4),(7,20),(11,176)}`,
`else = 0`. The recurrence is then evaluated for `L = 0..14` and compared with
the independently computed `n = 8` census (`A/B/C` agree). **Zero mismatches.**
The measured deficits `2·c(L) − c(L+1)` are

```
L =  0  1  2  3  4  5  6  7  8  9 10  11 12 13
      0  0  0  4  0  0  0 20  0  0  0 176  0  0
```

i.e. nonzero exactly at `L = 3, 7, 11` with the stated values `4, 20, 176`.
This is the exact content A315 claims, checked externally.

Recorded predictions parsed from A315 (`a315_rec_13`, `a315_rec_14`,
`a315_census_13`, `a315_census_14`) are `5152`, `10304`; both agree with all
three routes.

### 1.5 A316's bare `def : Prop`

`parse_a316` reads

```
def a316_cutFree10_L16_first_cell : Prop :=
  (a296_cutFreeList 10 16).length = 39340
```

as `(10, 16, 39340)`, and reads the kernel-proved point
`a316_cutFree10_L10_count` as `(10, 10, 688)`. Both agree with routes A/B/C.
The width-8 threshold is measured, not assumed: **width 8 has 0 matches over
all 65535 words of length ≤ 15**, and the parsed `a316_width8_live_at_16`
witness `1111111100000000` does match at `k = 8`. Consequently
`census(10,L) = census(8,L)` for every `L ≤ 15`, and at `L = 16` the width-8
gate kills exactly `41216 − 39340 = 1876` words.

### 1.6 Verdicts

* **A315: NO DISAGREEMENT.** The recurrence reproduces every census point
  `L = 0..14` and the corrections are exactly the measured deficits; the two
  predictions `5152` and `10304` agree on three code-disjoint routes.
  **A315's acceptance is therefore not voided by this lane.** (This is an
  external-check verdict, TIER: EVIDENCE; it does not replace the kernel
  proof and does not extend the kernel claim.)
* **A316: NO DISAGREEMENT.** `39340` agrees on three routes. The value remains
  a **measurement**, not a kernel theorem (`def : Prop`, never asserted).

### 1.7 Two-route summary table

| prediction | route A (word + literal `MatchAt`) | route B (segment DP) | route C (closed form) | verdict |
| :--- | --: | --: | --: | :--- |
| `|cutFree 8 13|` | **5152** | **5152** | **5152** | MATCH (A315) |
| `|cutFree 8 14|` | **10304** | **10304** | **10304** | MATCH (A315) |
| `|cutFree 10 16|` | **39340** | **39340** | **39340** | MATCH (A316) |

---

## 2. Job 2 — Front-C cross-check of Round 149 / Round 150

### 2.1 What was parsed, and from where

`turn`, `move`, `Direction.left`, `Direction.right`, `flip`, `step` and `blank`
are parsed out of `LangtonsAnt.lean`. `turn`'s `if black then d.left else
d.right` is read as two branch names; `Direction.left/right` as four arms each;
`move` as four offset arms (`(p.1, p.2 ± 1)`, `(p.1 ± 1, p.2)`). The parsed
tables equal hand-written tables on all `2×4` and `3×4` inputs (axis
`LANG_TWIN`):

```
turn branches: black -> d.left, white -> d.right
Direction.left  {'north': 'west', 'east': 'north', 'south': 'east', 'west': 'south'}
Direction.right {'north': 'east', 'east': 'south', 'south': 'west', 'west': 'north'}
move offsets    {'north': (0, 1), 'east': (1, 0), 'south': (0, -1), 'west': (-1, 0)}
```

`LangtonsAnt.lean` defines only `blank`; the other three canonical boards are
parsed from the files that define them — `singleBlack` from
`DelayedHighway.lean` (instantiated at `singleBlackOrigin := singleBlack (0,0)`
in `Round92`) and `twoBlack` / `twoBlackDiag` from `Round92` / `Round97`.
All four are `pos = (0,0)`, `dir = .north`; the parsed black-cell sets are
`[]`, `[(0,0)]`, `[(1,0),(2,0)]`, `[(0,0),(1,1)]` (axis `BOARD_PARSE`).

The rank vocabulary is parsed from `Round62` (`arcAt`), `r69_rank_defs.lean`
(`SameEdge`, `firstVisitAt`, `freshLand`, `firstEdgeAt`, `vertsUpTo`,
`edgesUpTo`, `VupTo`, `EupTo`, `rUsedUpTo`) and `Round80`
(`revisitCount s N = N − EupTo s N`); 17/17 normalized patterns are present
(axis `RANK_PATTERNS`). The implementation is

```
V(N)  = |{p_0, …, p_N}|                        (distinct vertices)
E(N)  = |{[p_t, p_{t+1}] : 0 ≤ t < N}|          (distinct undirected edges)
r(N)  = E(N) + 1 − V(N)                         (Nat-truncated)
rev(N)= N − E(N)                                (Nat-truncated)
```

with `SameEdge a b := a = b ∨ a = (b.2, b.1)`. No truncation fires on any
measured point (`E + 1 ≥ V` throughout); this is measured, not assumed.

### 2.2 The four-board dictionary table (`rUsedUpTo`, `revisitCount`)

```
  board           N=9 (V,E,r,rev)  N=10 (V,E,r,rev)  N=11 (V,E,r,rev)  N=12 (V,E,r,rev)
  blank           9:(7, 8, 2, 1)  10:(8, 9, 2, 1)  11:(9, 10, 2, 1)  12:(10, 11, 2, 1)
  singleBlack     9:(7, 8, 2, 1)  10:(7, 8, 2, 2)  11:(8, 9, 2, 2)  12:(9, 10, 2, 2)
  twoBlack        9:(8, 8, 1, 1)  10:(9, 9, 1, 1)  11:(10, 10, 1, 1)  12:(11, 11, 1, 1)
  twoBlackDiag    9:(7, 8, 2, 1)  10:(7, 8, 2, 2)  11:(8, 9, 2, 2)  12:(9, 10, 2, 2)
```

Cross-checks:

* `twoBlack` at `N = 10` is `(V,E,r,rev) = (9,9,1,1)` — exactly Round 150's
  `r150_N10_rank_one_witness` (`rUsedUpTo tbBoard 10 = 1 ∧ revisitCount tbBoard
  10 = 1`).
* No board has `r ≤ 1` **and** `rev ≥ 2` at `N = 9,10,11,12`.
* `twoBlack` keeps `r = 1`, `rev = 1` at `N = 11,12`; the Round 150
  `rev = 2` antecedent is **not** met by any dictionary board.
* `singleBlack` and `twoBlackDiag` have identical 12-step paths: the `(1,1)`
  cell is never read within the horizon.
* **Kernel-table cross-check.** `Round89BlankProfileTable.lean` has
  kernel-proved `decide` theorems `blank_profile_9 .. blank_profile_12` with
  `(V,E,r,revisit) = (7,8,2,1), (8,9,2,1), (9,10,2,1), (10,11,2,1)`; the
  parsed dynamics reproduces all 17 kernel-checked points N = 0..16 exactly
  (axis `R89_BLANK`). This is the strongest available check that the
  text-level `turn`/`move`/rank reading is the intended one.
* A second route reads the colours off the board run and recomputes the
  positions from `turn`/`move` alone (`posListOf`-equivalent); it agrees on all
  `4 × 4` points (axis `BOARD_VS_SEQ`).

### 2.3 Round 149's `N = 10` emptiness (re-derived)

An exhaustive census over all `4 × 2^10 = 4096` colour sequences (the set of
states at that fixed horizon, up to translation; every state yields a
realizable sequence and conversely) gives, **per direction**:

```
north  seqs 1024  realizable 448  r<=1 688  real&r<=1 386  r<=1&rev>=2 152  real corridor 0
east   ... identical ...
south  ... identical ...
west   ... identical ...
```

`realizable` here is `realizableL` reconstructed from the same parsed
`turn`/`move`; the fast last-visit form is compared with the literal
Round-149 quantifier form on all `4 × 2^N` sequences for `N = 10, 11`
(0 mismatches, axis `REALIZABLE_EQUIV`).

Parsed Round-149 header numerals are `688 / 386 / 152 / 0`, and the re-derived
per-direction quadruple is exactly `(688, 386, 152, 0)` (axis `R149_HEADER`);
the totals over 4096 pairs are `2752 / 1544 / 608 / 0`. Therefore
**Round 149's `N = 10` cell is empty for realizable pairs: 0** — confirmed
externally (axis `R149_N10_EMPTY`). The realizable pair counts also reproduce
the archive numerals `1048` at `N = 9` and `1792` at `N = 10` (per direction
`262` and `448`).

### 2.4 Round 150's `N = 11` confinement

The theorem `r150_N11_counterexample_confines` says: if
`rUsedUpTo s 11 ≤ 1` and `2 ≤ revisitCount s 11`, then

```
rUsedUpTo s 10 = 1 ∧ revisitCount s 10 = 1 ∧
rUsedUpTo s 11 = 1 ∧ revisitCount s 11 = 2 ∧
VupTo s 11 = VupTo s 10 ∧ EupTo s 11 = EupTo s 10 ∧
firstEdgeAt s 10 = false ∧ freshLand s 10 = false.
```

Measured over the exhaustive colour-sequence census at `N = 11`:

* **Over realizable sequences (all states): the antecedent is empty —
  0 instances.** So the confinement is **vacuously true** at this horizon:
  no state has `r(11) ≤ 1` and `rev(11) ≥ 2`. Equivalently the `N = 11`
  corridor is empty at this finite horizon, and the conclusion's numeric
  pattern (`rev = 1` at 10, `rev = 2` at 11) has **no realizable instance**.
* **Non-vacuous step-law slice**: over all colour sequences with
  `rev(10) ≤ 1` (so the `N = 10` cell is available as an input) and
  `r(11) ≤ 1`, `rev(11) ≥ 2`, there are **128 instances and 0 conclusion
  violations**. The rank-1 / one-revisit → two-revisit arithmetic is therefore
  non-vacuously confirmed on that slice (all 128 are non-realizable, so this is
  a check of the arithmetic, not of a state).
* **The realizability filter is load-bearing**: over *all* `4 × 2^11 = 8192`
  colour sequences the antecedent has **1216** instances and the conclusion
  **fails on 1088** of them (they have `rev(10) = 6` or similar, contradicting
  Round 149's N = 10 cell). Round 150's theorem is a statement about *states*,
  and only the realizable filter selects states.
* Round 150's proof ingredients hold on all 8192 pairs: `V`, `E` nondecreasing,
  `rev(N+1) ≤ rev(N) + 1`, `r` nondecreasing — 0 violations.
* `V(11) = V(10)` and `E(11) = E(10)` in the conclusion already imply
  `freshLand s 10 = false` and `firstEdgeAt s 10 = false`, so those two
  conjuncts are covered by the checked V/E-frozen condition.

The corridor is empty for realizable pairs at **every** horizon
`N = 9, 10, 11, 12` (per-direction counting: `0, 0, 0, 0`). This is a
finite-horizon fact, not a global one.

### 2.5 The mandated caveat

**A finite dictionary census can only FAIL to refute a `∀`-statement, never
prove one.** The four-board table is a spot check; none of the four boards
refutes the rank-1 envelope, and that is all a dictionary can establish.
Separately, the *fixed-horizon* statement (`∀ states, r(N) ≤ 1 → rev(N) ≤ 1`
for this one `N`) **is** settled exhaustively here, because the colour-sequence
census covers every state at that horizon; that is what confirms Round 149's
`N = 10` cell. Nothing is claimed for `N ≥ 13`, and nothing is claimed globally.

### 2.6 Job-2 mutation controls (all caught)

`turn` branches exchanged; `move` north arm `p.2 + 1 → p.2 − 1`; `SameEdge`
symmetry dropped; `twoBlack`'s second cell moved `(2,0) → (3,0)`; the
realizability filter dropped. Each changes the parsed object and the audit
fails it (`CAUGHT`).

---

## 3. Job 3 — family-18/20/21 clause arithmetic

### 3.1 Clause counts and the linear law

Clause definitions are parsed by name (`clause<H>_b<band>_<tag> (t L : Int) :
Bool`), so list-valued `def`s are excluded. `CaseI90`'s family-17 `pred90` is a
disjunction, so its clauses are counted as banded disjuncts (`k86 t L = b`).

```
  fam    q      src      b0   2q+2     b1   4q+4  status
  17     7      Case     16     16     32     32  HOLDS
  18     8      Case     18     18     36     36  HOLDS
  19     9      Case     20     20     40     40  HOLDS
  20     10     Case     22     22     44     44  HOLDS
  21     11     Case      0     24     12     48  UNDECIDED
```

* `q = 8` (`CaseI105`): **18 band-0 + 36 band-1** — the brief's numerals,
  confirmed.
* `q = 10` (`CaseI108`): **22 band-0 + 44 band-1** — the brief's numerals,
  confirmed.
* `q = 11` (`CaseI107`): **12 band-1 only**, and it is a *prefix* (3 clauses per
  heading, runs shifted: `E/W r1..r3`, `N/S r2..r4`), not a full band-1 table.
  The law predicts `24 + 48`; **the data cannot decide it** → `UNDECIDED`.
* Family 17 (`pred90`, all four bands) and family 19 (`CaseI103`, 20 + 40) are
  the two extra decidable datapoints; both satisfy the law.

The **structural** decomposition is also checked where per-clause defs exist:

```
band-0 = W_b0 + S_b0, each (1 + q) clauses      = 2q + 2
band-1 = E_b1 (q) + N_b1 (q+2) + W_b1 (q+1) + S_b1 (q+1) = 4q + 4
```

holds for families 18, 19, 20.

### 3.2 `TMIN` measurement and status

Every published clause's window arithmetic is reconstructed from the parsed
body atoms (band, offset base `L − 1·(b·t − 1)`, lower cut, upper cut
`m(t) + 1 + j·t`, parity conjunct) and its least witness `t ∈ [1,40]` is
measured:

```
  fam18  published clauses  54 ; inhabited t=4  54 ; t=5  54 ; published-slice TMIN 3
  fam19  published clauses  60 ; inhabited t=4  60 ; t=5  60 ; published-slice TMIN 3
  fam20  published clauses  66 ; inhabited t=4  66 ; t=5  66 ; published-slice TMIN 3
  fam21  published clauses  12 ; inhabited t=4  12 ; t=5  12 ; published-slice TMIN 3
```

`m105` and `m108` are the same potential, `2·((t−1)/2) − 2`; its zero set is
`{3, 4}` over all `Int` and `{4}` on `[4,200]` (parsed, exhaustive on
`[−1000,1000]`). This is the horizon source of the `5` figure:

* **`FAM18_TMIN = 5` — EXTRAPOLATION for the full table.** `CaseI105` is
  complete only for bands 0 and 1 (54 clauses, mechanically extrapolated from
  the q = 7 `pred90`, **not** BFS-verified); bands 2 and 3 are absent. The
  published slice's measured TMIN is **3** (MEASUREMENT), so no published
  clause witnesses 5.
* **`FAM20_TMIN = 5` — EXTRAPOLATION for the full table.** `CaseI108` is
  complete only for bands 0 and 1 (66 clauses); bands 2 and 3 are absent; the
  published slice's TMIN is **3** (MEASUREMENT).
* **`FAM21_TMIN` — UNDECIDED / UNVERIFIED.** `CaseI107` is a 12-clause band-1
  prefix; there is no band-0 and no full band-1 table.

The brief asks for `EXTRAPOLATION` "unless the clause table exists": the
band-0/1 tables exist, the **full** tables do not, so `5` stays an
EXTRAPOLATION for the full table while `3` is a MEASUREMENT on the published
slice.

### 3.3 Job-3 mutation controls (all caught)

Family 18 band-0 `18 → 17`; family 20 band-1 `44 → 45`; family 18 `q 8 → 9`;
family 21 prefix relabelled a complete table (then `0 ≠ 24`, `12 ≠ 48`). Each
flips the law audit to `FAILS`.

---

## 4. Controls, assertion ledger, mutation ledger

* **AXES = 23/23 MATCH**
* **positive = 27/27**, **negative = 5/5**, **ASSERTIONS = 32/32**
  (positive and negative listed separately; axes are not concatenated into
  this figure)
* **CAUGHT = 16/16** mutation controls:

```
CAUGHT  LANG_MUT_TURN              turn black/white branches exchanged
CAUGHT  LANG_MUT_MOVE              move north arm p.2 + 1 -> p.2 - 1
CAUGHT  LANG_MUT_SAMEEDGE          SameEdge symmetry dropped (reverse arc no longer identified)
CAUGHT  LANG_MUT_BOARD             twoBlack second cell moved (2,0) -> (3,0)
CAUGHT  LANG_MUT_REALIZABILITY     dropping the realizability filter makes the confinement conclusion fail on 1088 sequences
CAUGHT  FAM_MUT_B0                 family 18 band-0 18 -> 17
CAUGHT  FAM_MUT_B1                 family 20 band-1 44 -> 45
CAUGHT  FAM_MUT_Q                  family 18 q 8 -> 9
CAUGHT  FAM_MUT_PREFIX_AS_TABLE    family 21 prefix relabelled a complete table
CAUGHT  A315_MUT_ELSE              trailing `else 0` -> `else 1`
CAUGHT  A315_MUT_CORR11            correction at L = 11: 176 -> 177
CAUGHT  A315_MUT_CORR3             correction at L = 3: 4 -> 5
CAUGHT  A315_MUT_BASE              recurrence base 1 -> 2
CAUGHT  A315_MUT_PRED13            recorded prediction 5152 -> 5153 no longer matches route B
CAUGHT  A316_MUT_PRED              recorded prediction 39340 -> 39341 no longer matches route B
CAUGHT  A315_MUT_COEF              recurrence coefficient 2 -> 3
```

The two required teeth are present and caught: the **trailing constant** of the
A315 correction (`else 0 → else 1`, caught at `L = 0/1`) and a **clause count**
(family 18 band-0 `18 → 17`, family 20 band-1 `44 → 45`, both caught).

### 4.1 Independent re-derivation vs round 39

Round 39's script was **read** (as text) and **not** imported, copied or
modified. Parts of round 39 re-derived independently here: the three cut-free
routes (route B is a different segment/deviation DP, not round 39's per-column
`(a,b)` DP); the SOURCE-pattern reading of A219/A295/A296/A298/A311; the
documented `A310` gated numerals; the `n = 10` census (round 39 never computed
`39340`). Parts **new to round 40** (absent from round 39): the A315 recurrence
audit (constants, base, coefficient, per-`L` deficits, prediction parse) and the
A316 `def : Prop` adjudication; the `turn`/`move`/board text parsers and the
four-board `rUsedUpTo`/`revisitCount` table; the Round 150 `N = 11` confinement
audit (including the 128-instance non-vacuous slice and the 1088-violation
all-sequence control); the family-17..21 clause-count law audit and the
published-slice TMIN measurement with its EXTRAPOLATION labelling.

---

## 5. UNVERIFIED (explicit)

1. **Not kernel-checked.** Everything here is TIER: EVIDENCE. No `.lean` was
   compiled or imported; the A315/A316 kernel claims, the Round 149/150 kernel
   theorems and the family tables remain kernel statements and are not
   re-proved here.
2. **Horizon ceilings.** Cut-free enumeration stops at `L = 16` for `n = 10`
   (routes B/C run to `L = 18` only); nothing is claimed for larger `L`.
   `n = 10` has no recurrence in this lane (A316 explicitly transfers none).
3. **Front-C horizons.** The corridor is checked at `N = 9,10,11,12` only.
   Nothing is claimed for `N ≥ 13`, and nothing globally. `N = 11` emptiness is
   a measurement (the Round 150 file leaves it conditional on the named step
   obstruction).
4. **Family tables.** Bands 2 and 3 are absent from `CaseI105`/`CaseI108`;
   family 21 has no complete table at all. The linear law is verified only for
   the decidable `q = 7,8,9,10` slices; `q ≥ 12` is unverified. The tables'
   own files say they are mechanical extrapolations, not BFS censuses; this lane
   does not change that status.
5. **Semantic reading.** The cut-free semantics and the rank vocabulary are
   reconstructed from source *text*. The pattern checks and the reproduction of
   the accepted numerals (`172, 344, 688, 1376, 2576`, the `A310` gated points,
   Round 149's `688/386/152/0`) make a misreading unlikely, but it is not
   kernel-checked.
6. **Round 150's `N = 12` cell** is not adjudicated beyond the corridor-count
   measurement (`0` realizable pairs at `N = 12`).
7. **`r150_N11_step_obstruction_open`** itself is not proved; the measurement
   says it holds at `N = 11` (the corridor is empty there), which is evidence,
   not a proof.

---

## 6. CONFLICT REPORT

**No conflict with the brief.** Every numeral and identification it states was
verified against the source text:

| brief claim | source reality | verdict |
| :--- | :--- | :--- |
| A315 corrections `4 @ L=3, 20 @ L=7, 176 @ L=11, else 0` | parsed exactly | AGREE |
| A315 predicts `|cutFree 8 13| = 5152`, `|cutFree 8 14| = 10304` | parsed, three routes agree | AGREE |
| A316 `def : Prop` `|cutFree 10 16| = 39340` | parsed, three routes agree | AGREE |
| `CaseI105` q = 8: `18` band-0 + `36` band-1 | parsed 18 + 36 | AGREE |
| `CaseI108` n = 20, q = 10: `22` + `44` | parsed 22 + 44 | AGREE |
| `CaseI107` n = 21 prefix: `12` band-1 only | parsed 0 + 12, prefix | AGREE |
| Round 150 confinement: rank 1, one revisit at N=10, two at N=11 | theorem text matches; conclusion has no realizable instance at N=11 (antecedent empty) | AGREE (see scope note 2) |

Scope notes (not conflicts):

1. **Board file locations.** `LangtonsAnt.lean` defines only `blank`. The other
   three "dictionary" boards are parsed from `DelayedHighway.lean`
   (`singleBlack`), `Round92` (`twoBlack`) and `Round97` (`twoBlackDiag`); the
   dynamics (`turn`/`move`/`flip`/`step`) comes from `LangtonsAnt.lean`.
2. **Round 150 is vacuously sharp at N = 11** on the measured state set: the
   antecedent `r(11) ≤ 1 ∧ rev(11) ≥ 2` has 0 realizable instances, so the
   "exactly two revisits at N = 11" conclusion is not exhibited by any state at
   that horizon. The step arithmetic is nevertheless confirmed on the
   128-sequence slice where `rev(10) ≤ 1`. This is a finding about the horizon,
   not a contradiction of the theorem.
3. **`FAM18_TMIN`/`FAM20_TMIN`.** The brief's "unless the clause table exists"
   is satisfied only for bands 0/1; the full tables do not exist, so `5` remains
   an EXTRAPOLATION and the published-slice measurement is `3`, not `5`.

---

## 7. Reproduction (one block)

```
cd /root/langtonsant
python3 scripts/fam_census_round40.py --all | sed -n '1,157p'
python3 scripts/fam_census_round40.py --selftest
python3 scripts/fam_census_round40.py --quiet
```

Observed: `AXES 23/23 MATCH`, `ASSERTIONS=32/32 (positive 27/27, negative
5/5)`, `CAUGHT=16/16`, `DISAGREEMENT_COUNT=0`, exit status `0`. The three
prediction cells are `5152`, `10304`, `39340`; the four-board `N = 10` cell is
`twoBlack (9,9,1,1)`; the Round 149 header `688/386/152/0` is reproduced and the
`N = 10` realizable corridor is `0`; the family law holds for `q = 7,8,9,10`
and is `UNDECIDED` at `q = 11`.

SELF_HASH: md5 of the first 574 lines (this line excluded) = `d4424195dd7159b2662dcc5e921f9e31` ; full file = 575 lines ; full-file md5 is quoted in the lane handoff and is not reproducible from inside the file.
