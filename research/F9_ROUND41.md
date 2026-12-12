# Round 41 / lane F9 — six independent adjudications: `39340`, a fourth route to `10304`, family-18 bands 2/3, Round151's witness, BP154's ratio, A314 provenance

**TIER: EVIDENCE — external exact computation. NOT a theorem. Nothing on this page enters the Lean trust base.**

This lane wrote **no** `.lean` file, ran **no** `lake build`, compiled **nothing**, and
opened **no** `.olean`. Every Lean input is opened as **text only**
(`open(..., "r")`) and parsed; `SingleBlackEarly` / `SingleBlackFull` were not
touched. This lane owns exactly two files:

* `scripts/fam_census_round41.py` (1891 lines, md5 `860855d5b2df53952311143a8e31950c`)
* `research/F9_ROUND41.md` (this note)

`scripts/fam_census_round40.py` was read as text (the base) but is **not
imported, not copied and not called**. The four cut-free routines, the source
parsers, the clause parser and the BP154 routines are written from scratch for
this round. The round-40 script was not modified.

---

## 0. Answers in one screen

| # | question | measured answer | verdict |
| :-- | :--- | :--- | :--- |
| 1 | `\|cutFree 10 16\|` (A316's bare `def : Prop`) | **`39340`** on four code-disjoint routes A/B/C/D; A318's `L ≤ 15` collapse replayed; width 8 first bites at `L = 16` | **MATCH** |
| 2 | `\|cutFree 8 14\|` by a **fourth** route | **`10304`** from the parity-half profile join D (and A/B/C = `10304`) | **MATCH** |
| 3 | family 18 bands 2/3 | `CaseI105` and `CaseI108` declare **0 band-2 and 0 band-3 clause defs**, no lists, no counts | **UNDECIDED** / `BAND23_UNDEFINED_IN_SOURCE` |
| 4 | Round151 `r151_tbBoard_N10_N11_witness` | N=10 `(V,E,r,rev) = (9,9,1,1)`, N=11 `(10,10,1,1)`, step 10 `firstEdgeAt = freshLand = true` | **MATCH** |
| 5 | BP154 first-passage recurrence and ratio | 0 recurrence violations for `n ≤ 11, k ≤ 11`; `n·F = k·fiber` on all 30 nonzero cells at `n ≤ 10`, 0 failures | **MATCH** |
| 6 | A314 provenance | 5152 reconfirmed on four independent routes; repaired A314 md5 `36dc2a953dd67deea17a5e137518e57f`, gate 26/26 rows | **MATCH** (citation changed) |

`DISAGREEMENT_COUNT=0`. Exactly one item is **UNDECIDED**, and it is undecided
because the two named source files contain no band-2/3 clause content at all —
not because a computation disagreed.

### Exact commands, observed exit codes

```bash
cd /root/langtonsant
python3 -m py_compile scripts/fam_census_round41.py   # rc 0
python3 scripts/fam_census_round41.py --selftest      # rc 0
python3 scripts/fam_census_round41.py --quiet         # rc 0
python3 scripts/fam_census_round41.py --all           # rc 0
```

Two consecutive `--all` runs are **byte-identical** (`cmp` clean, md5
`ff03db41fea77c6e3eadfd79b50129cb`). There is no clock, no randomness, no
`hash()` ordering, no environment read and no unordered container in any
printed order. The script takes roughly 20–60 s per run on this machine.

Closing lines of `--all`:

```
A/B/C=MATCH
SOURCE_REPLAY=MATCH (atoms 24/24, comparisons 135500)
SELFTEST_PASS=25/25 (positive 13/13, negative 12/12)
CAUGHT=17/17
DISAGREEMENT_COUNT=0
TIER: EVIDENCE — external exact computation, not a theorem
```

---

## 1. ITEM 1 — `|cutFree 10 16| = 39340`

### 1.1 The reading (parsed, not assumed)

`a296_toBlock w = (r,r,r,r)` with `r = (w[0::2], w[1::2])`; a width-`k` match is
the four literal `A219.MatchAt` equations on four copies of the prefix row.
Route A evaluates the four literal `MatchAt` comparisons on the four copies,
with no collapse and no criterion assumed. Routes B/C/D use the surviving
widths, which are re-derived here rather than read: with `ones = c_ev + c_od`
and `sgn = c_od − c_ev`, the four equations are equivalent to
`2·c_ev = k` and `2·c_od = k`, and a width-`k` match also needs `k ≤ L//2`.
The equivalence is checked numerically by route A agreeing with B/C/D on every
computed point, including the `(5,12)` control.

### 1.2 Four code-disjoint routes

* **Route A — word enumeration.** All `2^16` words; for each live `k` build the
  four row copies and evaluate the literal equations. Independent of any
  criterion or closed form.
* **Route B — per-column count DP.** State = `(ones in ev prefix, ones in od
  prefix)`; each column adds one ev bit and one od bit (4 choices); a live
  boundary `j` kills state `(j/2, j/2)`; an odd `L` adds one free trailing ev
  bit. No word is built and no `MatchAt` is called.
* **Route C — inclusion–exclusion closed form.** For `S = {k_1 < … < k_r}`,
  `|A_S| = (Π_j C(dk_j, dk_j/2))^2 · 2^(L − 2·max S)`; sum with `(−1)^|S|`.
* **Route D — parity-half profile join** (the new fourth route, used for
  ITEM 2; also run here as a bonus). Enumerate the ev half and the od half
  separately, group each by the vector of cumulative ones at the live widths,
  then join profile pairs. A pair survives iff no live width has both counts
  equal to `k/2`. No per-word test, no column stepping.

### 1.3 The table

```
  n   L      A(word)  B(colDP)  C(IE)  D(profile)   A316 def      A318 bare def
  10  16      39340     39340    39340     39340    (10,16,39340) (10,16,39340)
   8  14      10304     10304    10304     10304    -             -
   8  13       5152      5152     5152      5152    -             -
   5  12       2752      2752     2752      2752    -             -
```

All four routes agree point by point; the `n = 5` control is `2752`.

### 1.4 A318's collapse range, replayed

Parsed from source:

* `a318_cutFreeList_10_eq_8_range (L) (hL : L ≤ 15)`;
* `a318_census_double_ge16 (L) (hL : 16 ≤ L)`;
* `a318_census_10_11..15 = 1376, 2576, 5152, 10304, 20608`;
* `a318_width6_deficit_176`;
* the bare `def a318_cutFree10_L16_first_cell : Prop := … = 39340`.

Measured with route B/C:

```
census(10,L) = census(8,L) for every L = 0..15
census(10,16) = 39340      census(8,16) = 41216      difference = 1876
2 * census(10,15) = 41216  (so the 15 -> 16 step does NOT double)
census(10,12) = 2576 = 2 * 1376 - 176   (the A318 / A315 176 deficit)
```

The width-8 window becomes live exactly at `L = 16 = 2·8` (a width-8 match needs
8 columns in each parity half). At `L = 16` there are **4900** raw width-8
matches over all 65536 words, of which **1876** are first hits after widths
2/4/6 — exactly `41216 − 39340`. Below `L = 16` width 8 cannot match (the
`Width` conjunct of `MatchAt` fails), which is the content of A318's
`a316_prefixMatchedDec_width8_false`/collapse argument.

### 1.5 Verdict

**ITEM1: MATCH.** `39340` is reproduced on four code-disjoint routes, and both
source records of it (`A316` and `A318`, each a bare `def : Prop`) parse to
`(10, 16, 39340)` and equal route A. This is a **measurement**: neither file
asserts the equality, and this lane does not make it a theorem.

---

## 2. ITEM 2 — `|cutFree 8 14| = 10304` by a fourth route

Route D (parity-half profile join) is the required fourth path. It shares no
code with A/B/C (no word enumeration, no column DP, no inclusion–exclusion) and
calls no round-40 function.

```
A/B/C/D = 10304 / 10304 / 10304 / 10304
A315's parsed `a315_rec_14` and `a315_census_14` = 10304
```

The same route also returns `5152` at `(8,13)` and `2752` at the `(5,12)`
control, both matching A/B/C.

**ITEM2: MATCH.** `10304` now has a fourth, code-disjoint confirmation; it is
still EVIDENCE, not a kernel theorem of this lane.

---

## 3. ITEM 3 — family 18 bands 2/3: `BAND23_UNDEFINED_IN_SOURCE`

### 3.1 What the two named files contain

Parsed by declaration name (`def clause<H>_b<band>[_<tag>] (t L : Int) : Bool`),
by clause-list membership and by count theorem:

```
file       fam  q   b0  b1  b2  b3   clause lists                 b2/b3 tokens
CaseI105   18   8   18  36   0   0   band0Clauses, band1Clauses    0 / 0
CaseI108   20  10   22  44   0   0   band0Clauses, band1Clauses    0 / 0
```

In both files there is **no** `def clause*_b2_*`, **no** `def clause*_b3_*`,
**no** `band2Clauses`/`band3Clauses` list, and **no** band-2/3 count theorem.
The files say so themselves: both headers state "bands 2/3 are entirely absent
from this file".

The band **partition** is defined (`k105`/`k108` have four bands with cuts
`L ≤ 9t−2`, `18t−3`, `27t−4`, resp. `11t−2`, `22t−3`, `33t−4`), but a
partition is not a clause table. There is no rule in either file that produces
the band-2/3 clause bodies.

**Required token: `BAND23_UNDEFINED_IN_SOURCE`.**

### 3.2 Sibling context (reported so the negative is scoped honestly)

This is **not** a repo-wide absence of the concept:

```
file       fam  q   b0  b1  b2  b3   note
CaseI103   19   9   20  40  24   4   band2Clauses 24 entries, band3Clauses 4 entries
CaseI90    17   7   16  32  20   4   pred90 banded disjuncts (all four bands)
```

`CaseI103` really does declare `clauseE_b2_*`, `clauseN_b2_*`, `clauseW_b2`,
`clauseS_b2_*` and `clauseE_b3_Am2`, `clauseE_b3_B`, `clauseN_b3_A`,
`clauseN_b3_B` (measured: `E_b2 10 + N_b2 10 + W_b2 1 + S_b2 3 = 24`;
`E_b3 2 + N_b3 2 = 4`). So the generating **concept** exists in the
family-19/family-17 files; it is simply **not instantiated at q = 8 or
q = 10**. No formula for `b2`/`b3` is claimed from two datapoints.

### 3.3 The band-0/1 law still holds where the tables exist

```
fam  q    b0  2q+2   b1  4q+4   status
17   7    16   16     32   32    HOLDS
18   8    18   18     36   36    HOLDS
19   9    20   20     40   40    HOLDS
20  10    22   22     44   44    HOLDS
21  11     0   24     12   48    UNDECIDED (12-clause band-1 PREFIX)
```

All 54 fam-18 and 66 fam-20 clauses are inhabited at `t = 4` and `t = 5`
(54/54, 54/54; 66/66, 66/66). The **published-slice least-`t` map** has maximum
**3** for both families (fam18: 23 clauses first inhabited at `t = 1`, 31 at
`t = 3`; fam20: 29 at `t = 1`, 37 at `t = 3`), which reproduces round 40's
"published TMIN = 3", not 5.

### 3.4 Verdict

**ITEM3: UNDECIDED — `BAND23_UNDEFINED_IN_SOURCE`.** The family-18 band-2/3
clause counts cannot be measured from `CaseI105`/`CaseI108` because no
band-2/3 clause content exists in them. This is a **negative** result and it
narrows the family-18 blocker: the missing piece is the q = 8 instantiation,
not the concept of bands 2/3.

---

## 4. ITEM 4 — Round151's `r151_tbBoard_N10_N11_witness`

`tbBoard` is parsed as `LangtonsAnt.Round92.twoBlack` (from `Round120`'s
abbrev); `twoBlack` is parsed from its own file as black cells `(1,0)`, `(2,0)`,
`pos = (0,0)`, `dir = north`. `turn`, `Direction.left/right`, `move` are parsed
from `LangtonsAnt.lean` and agree with hand-written tables on all `2×4` and
`3×4` inputs. `SameEdge`, `firstVisitAt`, `freshLand`, `firstEdgeAt`, `VupTo`,
`EupTo`, `rUsedUpTo` and `revisitCount` are implemented literally from the
`Round69`/`Round80` texts, and the literal filtered-range definitions agree with
set cardinalities on every `N = 0..13`.

The parsed witness theorem has 10 conjuncts; its numerals/recomputed values:

```
                     parsed in Round151    recomputed on tbBoard
N=10  V,E,r,revisit  9,9,1,1               9,9,1,1
N=11  V,E,r,revisit  10,10,1,1             10,10,1,1
VupTo 10 / 11        9 / 10                9 / 10
EupTo 10 / 11        9 / 10                9 / 10
firstEdgeAt 10       true                  true
freshLand 10         true                  true
```

The four-board dictionary of round 40 is not needed here; the witness is one
concrete board. Cross-check: the same parsed dynamics reproduces Round89's
kernel-proved blank profile table at all 17 points `N = 0..16`.

**ITEM4: MATCH.** All ten conjuncts are recomputed independently, including
both `true` flags at step 10.

---

## 5. ITEM 5 — BP154's first-passage law to `n ≤ 11, k ≤ 11`, and the ratio

### 5.1 The table

`F(n,k)` = number of length-`n` words whose walk first reaches `+k` at step `n`,
with the walk `Q(w,j) = j − 2·popcount(w[0..j))` and the literal `firstReach`
quantifier over `j ∈ range(n)` (so `F(0,0) = 1` and `F(n,0) = 0` for `n ≥ 1`).

```
       k=0   1   2   3   4   5   6   7   8   9  10  11
n= 0     1   0   0   0   0   0   0   0   0   0   0   0
n= 1     0   1   0   0   0   0   0   0   0   0   0   0
n= 2     0   0   1   0   0   0   0   0   0   0   0   0
n= 3     0   1   0   1   0   0   0   0   0   0   0   0
n= 4     0   0   2   0   1   0   0   0   0   0   0   0
n= 5     0   2   0   3   0   1   0   0   0   0   0   0
n= 6     0   0   5   0   4   0   1   0   0   0   0   0
n= 7     0   5   0   9   0   5   0   1   0   0   0   0
n= 8     0   0  14   0  14   0   6   0   1   0   0   0
n= 9     0  14   0  28   0  20   0   7   0   1   0   0
n=10     0   0  42   0  48   0  27   0   8   0   1   0
n=11     0  42   0  90   0  75   0  35   0   9   0   1
```

The witnesses agree: `F(3,1)=1`, `F(4,2)=2`, `F(5,3)=3`, fiber `(4,2)=4`.

### 5.2 The recurrence

For every `n ≤ 11` and `k ≤ 11` (121 cells),

```
F(n+1, k+1) = F(n, k) + F(n, k+2)        -- 0 violations
```

This extends the round-40 verification (`n ≤ 7, k ≤ 7`, 0 violations) to
`n ≤ 11, k ≤ 11`. The recurrence is against a from-scratch enumeration, not
against anything read from the Lean file.

### 5.3 The ratio `n·F / (k·fiber)`

`fiber(n,q)` = number of length-`n` words with `Q(w,n) = q` (the BP148
`bp148_voltageFiber`). For `n ≤ 10`, `k = 1..10`:

* **30 cells** have both sides nonzero and satisfy `n·F = k·fiber`;
* **80 cells** have both sides zero (wrong parity or `k > n`);
* **0 cells fail**.

The 30 equal nonzero cells `(n, k, F, fiber)`:

```
(1,1,1,1)   (2,2,1,1)   (3,1,1,3)   (3,3,1,1)   (4,2,2,4)   (4,4,1,1)
(5,1,2,10)  (5,3,3,5)   (5,5,1,1)   (6,2,5,15)  (6,4,4,6)   (6,6,1,1)
(7,1,5,35)  (7,3,9,21)  (7,5,5,7)   (7,7,1,1)   (8,2,14,56) (8,4,14,28)
(8,6,6,8)   (8,8,1,1)   (9,1,14,126)(9,3,28,84) (9,5,20,36) (9,7,7,9)
(9,9,1,1)   (10,2,42,210)(10,4,48,120)(10,6,27,45)(10,8,8,10)(10,10,1,1)
```

The `k = 0` column is excluded because the ratio is `0/0`; with the literal
definition `F(n,0) = 0` for `n ≥ 1` and `F(0,0) = 1`, both sides of
`n·F = k·fiber` are 0 in the `n ≥ 1` cells.

**ITEM5: MATCH.** The recurrence holds on every tested cell and the reflection
ratio `n·F = k·fiber` holds on every cell where it is defined and nonzero.
This is a finite numerical check of the reflection-principle identity; it is
**not** a proof of it, and this lane does not assert the identity.

---

## 6. ITEM 6 — A314 provenance

### 6.1 What was wrong in the round-39 citation

`research/F9_ROUND39.md` §0 row 1 cited A314 as

> "EVIDENCE, and a **concurrently landed kernel theorem agrees** (`A314`, §2.7)"

At that time A314 was **REJECTED** (it did not compile). A file that does not
compile cannot be a confirmation of anything, so that phrasing was not a valid
independent check. The numeral `5152` itself was correct — round 39's three
external routes found it — but the *provenance* label was wrong.

### 6.2 The corrected citation (this report)

> **5152 is confirmed by independent path computation**: four code-disjoint
> external routes A/B/C/D all return `5152` at `(8,13)`. Separately, the
> **repaired** A314 is a gating artefact recording the same numeral.

Measured:

```
repaired A314 file            md5 36dc2a953dd67deea17a5e137518e57f   428 lines
theorem a314_cutFree8_L13     (a296_cutFreeList 8 13).length = 5152
round-41 gate log            26 axiom-block rows, sorryAx 0, ofReduceBool 0
external routes A/B/C/D       5152 / 5152 / 5152 / 5152
```

The `26` figure is the number of `'LangtonsAnt.A314.<name>'` rows in
`research/gate-logs-2026-12-10-round41/r41_A314CutFreeEightThirteen.lean.log`,
i.e. the 26/26 row count of the lead re-gate, with no `sorryAx` and no
`ofReduceBool` line. This lane did not compile A314; it parsed the log and the
theorem text only.

**ITEM6: MATCH.** The report's citation is `INDEPENDENT PATH CONFIRMATION`,
not "kernel theorem agrees", and the repaired md5 is recorded. This is a
provenance correction to `F9_ROUND39.md`; no numeral changes.

---

## 7. Round-40 record audit

Every round-40 numeral that this lane re-derived is reproduced:

| F9_ROUND40 record | re-derived here | status |
| :--- | :--- | :--- |
| `\|cutFree 10 16\| = 39340` | 39340 on A/B/C/D | AGREE |
| `\|cutFree 8 14\| = 10304` | 10304 on A/B/C/D | AGREE |
| `\|cutFree 8 13\| = 5152` | 5152 on A/B/C/D | AGREE |
| width-8 gate kills `1876` (`41216 → 39340`) | 4900 raw, 1876 first hits | AGREE |
| `census(10,L)=census(8,L)` for `L ≤ 15` | measured `L = 0..15` | AGREE |
| family 18 `18 + 36`, family 20 `22 + 44` | 18+36, 22+44 | AGREE |
| family 21 `0 + 12` prefix, UNDECIDED | 0+12 prefix, UNDECIDED | AGREE |
| published-slice `TMIN = 3` | fam18/fam20 max least-t = 3 | AGREE |
| twoBlack N=10 `(9,9,1,1)`, N=11 `(10,10,1,1)` | same | AGREE |

**`RETRACTION:` none against `research/F9_ROUND40.md`.** No numerical or
labelling error was found in that note. The only correction in this round's
scope is the **round-39** provenance label described in §6, which is recorded
there as `PROVENANCE_CORRECTION` (the word "agrees" is retracted in favour of
"independent path confirmation"). It does not change any number.

---

## 8. Controls, assertion ledger, mutation ledger

* **AXES = 15/15 MATCH** (`CUTFREE_A_B`, `CUTFREE_A_C`, `CUTFREE_A_D`,
  `CUTFREE_B_C_RANGE`, `CUTFREE_ABC_10_16`, `CUTFREE_ABCD_8_14`,
  `A315_RECURRENCE`, `WIDTH8_AT_16`, `FAM_INHABITED`, `FAM_TMIN_PUBLISHED`,
  `FAM_LAW`, `LANG_TWIN`, `RANK_LITERAL_VS_SET`, `BP154_RECURRENCE`,
  `BP154_RATIO`).
* **positive 13/13**, **negative 12/12**, `SELFTEST_PASS=25/25`.
* **SOURCE_REPLAY = MATCH**, 24/24 atoms, **135 500** replayed comparisons:
  A315 recurrence/corrections/predictions; A316 prediction, kernel point and
  width-8 witness; A318 collapse bound, census numerals, deficit and bare Prop;
  `turn`/`Direction.left`/`Direction.right`/`move` against hand twins;
  `Round92.twoBlack` and `Round120.tbBoard`; the literal rank definitions on
  tbBoard; Round89's 17 blank-profile numerals; `CaseI105`/`CaseI108` band
  functions and counts; all 120 published clause bodies replayed on
  `t = 4..10, L = 0..160`; `CaseI103`'s 24+4 band-2/3 defs; A314's repaired
  numeral and gate log; BP154/BP148 definitions and witnesses.
* **CAUGHT = 17/17** mutations:

```
A315_MUT_ELSE              correction trailing else 0 -> 1
A315_MUT_CORR11            correction at L = 11: 176 -> 177
A315_MUT_BASE              recurrence base 1 -> 2
A315_MUT_COEF              recurrence coefficient 2 -> 3
A316_MUT_PRED              39340 -> 39341 no longer matches route A
A318_MUT_BOUND             collapse bound 15 -> 16 claims the false L=16 cell
LANG_MUT_TURN              turn black/white branches exchanged
LANG_MUT_MOVE              move north arm p.2 + 1 -> p.2 - 1
LANG_MUT_SAMEEDGE          SameEdge symmetry dropped
LANG_MUT_BOARD             twoBlack second cell (2,0) -> (3,0)
BP154_MUT_GE               first-passage inequality < -> >=: 6 recurrence failures
BP154_MUT_RHS_DATA         wrong RHS F(n,k)+F(n,k+1): 55 failing cells
BP154_MUT_RHS              parsed recurrence k+2 -> k+1: not the theorem text
FAM_MUT_B0                 family 18 band-0 18 -> 17
FAM_MUT_B1                 family 20 band-1 44 -> 45
FAM_MUT_Q                  family 18 q 8 -> 9
FAM_MUT_PREFIX_AS_TABLE    family 21 prefix relabelled a complete table
```

The `--all` and `--selftest` modes both print the positive controls before the
negative ones (13 ≥ 8 and 12 ≥ 8) and both end with the same
`SELFTEST_PASS=25/25` ledger.

---

## 9. UNVERIFIED (explicit)

1. **Nothing here is kernel-checked.** No `.lean` was compiled or imported, no
   `.olean` opened; A315/A316/A318/A314, Round151, BP154 and the family tables
   remain kernel (or bare-Prop) statements and are not re-proved here.
2. **`39340` is still a measurement.** Both A316 and A318 carry it as a bare
   `def : Prop`; this lane confirms the number, it does not assert it.
3. **Horizon ceilings.** Cut-free values are computed for `L ≤ 18` (route B/C)
   and enumerated only at the commissioned points (`L = 16` for `n = 10`,
   `L = 14`/`13` for `n = 8`, `L = 12` for `n = 5`). Nothing is claimed for
   larger `L`.
4. **Family bands 2/3.** For family 18 q = 8 and family 20 q = 10 the band-2/3
   clause content does not exist in the named files; no count is computed.
   CaseI103's 24+4 is a sibling precedent, not a family-18 table.
5. **BP154 ratio.** The identity is checked only on `n ≤ 10, k = 1..10`; the
   recurrence only on `n ≤ 11, k ≤ 11`. The reflection identity itself is not
   proved here.
6. **A314.** Its md5, theorem numeral and gate-log row count are recorded from
   text; its proof was not read or re-checked, and this lane ran no Lean.
7. **Round151.** The witness is one concrete board (`tbBoard`); no statement is
   made about other boards or other horizons beyond the two computed points.

---

## 10. Reproduction

```bash
cd /root/langtonsant
python3 -m py_compile scripts/fam_census_round41.py
python3 scripts/fam_census_round41.py --selftest
python3 scripts/fam_census_round41.py --quiet
python3 scripts/fam_census_round41.py --all
```

Observed: `PY_COMPILE_RC=0`, `SELFTEST_RC=0`, `QUIET_RC=0`, `ALL_RC=0`;
`AXES 15/15 MATCH`; `SELFTEST_PASS=25/25 (positive 13/13, negative 12/12)`;
`SOURCE_REPLAY=MATCH (atoms 24/24, comparisons 135500)`; `CAUGHT=17/17`;
`DISAGREEMENT_COUNT=0`; two `--all` runs byte-identical
(md5 `ff03db41fea77c6e3eadfd79b50129cb`).

SELF_HASH: md5 of the lines above this footer = `6e371803cd37fcab192535abfcc3c1b4` ; full-file md5 is quoted in the lane handoff and is not reproducible from inside the file.
