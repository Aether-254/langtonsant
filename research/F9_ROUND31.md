FILE=scripts/fam_census_round31.py LANE=F9 EMPTY_T={4} FAM18_TMIN=5 md5=1b604fd5a3bb0a6571506c25dcf6f576

# Round 31 / lane F9 — the family-17 `t = 4` empty window, by census

TIER: **EVIDENCE**. External exact-integer computation outside the Lean kernel.
Nothing below is a theorem, nothing below entered the trust base, and **no `.lean`
file was written, compiled or asserted to be correct** by this lane.

Run it:

```
cd /root/langtonsant
python3 scripts/fam_census_round31.py --all          # full report, ~3.6 s
python3 scripts/fam_census_round31.py --quick        # summary only
python3 scripts/fam_census_round31.py --selftest-only
python3 scripts/fam_census_round31.py --readonly-check
```

Two consecutive `--all` runs are byte-identical (`cmp` → identical), and the
script prints its own md5 in its last block, so the report below is pinned to
the exact bytes that produced it:

```
assertions: 57 PASS / 57 total  (47 positive, 10 negative/control)
FILE=scripts/fam_census_round31.py LANE=F9 EMPTY_T={4} FAM18_TMIN=5 md5=1b604fd5a3bb0a6571506c25dcf6f576
```

---

## 0. Answers in one screen

| question | answer computed this round |
| :--- | :--- |
| `{t in 4..200 : m86 t = 0}` | **{4}** |
| is `m86 t = 0 ⟺ t = 4` true? | **true on the family domain `t ≥ 4`**, **false over all of ℤ** — `m86 3 = 0` too (Lean Euclidean `(3-1)/2 = 1 ⟹ 2·1−2 = 0`). Every family-17 lemma on disk carries `4 ≤ t`, so the usable answer is `{4}`. |
| classes empty at `t = 4` | **2 of 72** — `N/b3/#18` (the `(5,123,true)` class) and `W/b2/#16` (the `(5,79,false)` class). Nothing else is empty at any `t` in 4..200. |
| classes that *mention* the `m86` window | 71 of 72 — a degenerate window is *seen* by 71 classes but is actually **unsatisfiable for only 2**. |
| family-18 `m95` | **read**, not guessed: `CaseI95EighteenthFamilyPrefix.lean:63` `2 * ((t - 1) / 2) - 2` (the file landed at 09:58 today, mid-run). |
| `{t in 4..200 : m95 t = 0}` | **{4}**; over all of ℤ also `{3, 4}`. |
| family-18 forced minimum `t` | **5** (`FAM18_TMIN=5`) — for the **full** table; the 12 clauses that are actually published for family 18 are band-1 only and are **never** empty (measured, see §3.4). |
| fourth independent path | `succPQ` re-implemented from scratch; both witnesses reproduce the archived numbers exactly: `(123,.north),true → (79,.west)` and `(79,.west),false → (118,.north)`, `cap86 5 = 124`. |
| `rUsedUpTo blank N` at N = 13,14,15 | **3, 3, 4** — agrees with `Round140`. |

---

## 1. Method: parse, do not remember

Nothing in the script is a remembered constant. A hand-written Lean-expression
reader (`tokenize` → Pratt parser → source-to-source code generator →
`compile`) turns the `def` blocks on disk into Python callables, and every
closed form quoted in prose is **asserted** against the parsed function on a
whole range. Rejected inputs raise (`8 * nosuchfn t`, `1 +`, `1 + + 2 +`,
`(1, 2`, `if`, `1 ≤`, a free variable) — 8 of 8 negative inputs raise.

* `2 * ((t - 1) / 2) - 2` is **parsed**, then asserted to equal the published
  closed form `t-4 / t-3` at every `t` in 4..200 (0 exceptions).
* Lean's `Int` division is re-implemented as Euclidean (`emod(-1,2)=1`,
  `ediv(-3,2)=-2`), *not* as Python floor division — this is the whole reason
  `m86 3 = 0` and the reason the `t ≥ 4` hypothesis matters.
* Derived identities are asserted, not assumed:
  `cap86 t = 3·b86 t + t + m86 t` (0 exceptions on 4..200) and
  `k86 t L = L / b86 t` for **every** `t` in 4..200 and **every**
  `L` in `0..cap86 t` (0 exceptions). The first is what turns the band-3
  clauses into the offset window `[t, t+m86 t]`; the second is what lets a
  clause be confined to its own band.
* Clause predicates are hoisted (per-`t` constants lifted out of the inner
  loop) and the hoisted predicates are asserted equal to the verbatim ones on
  9 probe horizons × 72 clauses × every offset in the band.

Read-only is proved from the script's own AST (`--readonly-check`): 2 `open()`
sites, both mode `r`/`rb`, 0 non-read modes, 0 subprocess/socket/urllib calls,
no RNG, no clock in the default output. It uses `eval` + `compile` on **strings
generated from the `.lean` bytes**, never on anything else.

### Files read, with the line numbers this run actually used

| what | where |
| :--- | :--- |
| `a86 / b86 / m86 / cap86` | `scratch-codex/persist-d/CaseI86SeventeenthFamilyPrefix.lean:59,60,61,62` |
| `k86` / `o86` | `…CaseI86SeventeenthFamilyPrefix.lean:65,72` |
| `X86` / `c86` / `phi86` | `…CaseI86SeventeenthFamilyPrefix.lean:76,87,98` |
| the 72 atomic classes (`pred90`) | `scratch-codex/persist-d/CaseI90SeventeenthFamilyExtend.lean:132` (header "72 atomic classes"), clause table lines **138–214** |
| family-17 class owners | `scratch-codex/persist-d/CaseI91SeventeenthFamilyClasses.lean` (imports CaseI90; the clause *atoms* live in `pred90`, which is what is parsed) |
| `m84 / cap84` (fam 16) | `scratch-codex/persist-d/CaseI84SixteenthFamilyPrefix.lean:60,61` |
| `m80 / cap80` (fam 14) | `scratch-codex/persist-d/CaseI80Fam14Prefix.lean:32,33` |
| `m82 / cap82` (fam 15) | `scratch-codex/persist-d/CaseI82Fam14ClosureCaseSplit.lean:78,79` |
| ladder rule | `scratch-codex/persist-d/FamilyLadderRegistry.lean:68` |
| `a95 / b95 / m95 / cap95 / k95 / o95` | `scratch-codex/persist-d/CaseI95EighteenthFamilyPrefix.lean:61,62,63,64,67,74` (md5 `9534d5dbcbf5d8a26d687ef4660c702b`, 892 lines) |
| the 12 family-18 `Bool` clauses | `…CaseI95EighteenthFamilyPrefix.lean:238–262`, `eastClauses95` … `southClauses95` |
| the *other* `m95` | `scratch-codex/persist-d/Structural95LowerHalfR7BandSeven.lean:70,73,76` |
| `succPQ` / `lamPQ` / `u34` | `scratch-codex/persist-d/Structural34Q1.lean:51,46,41` |
| `Direction.right` / `Direction.left` / `blank` | `LangtonsAnt.lean:21,27,260` |
| archived witness numbers | `CaseI93SecondFamilyWitness.lean:50–56`, `CaseI94ThirdFamilyWitness.lean:48–54` |
| `rUsedUpTo / VupTo / EupTo` | `scratch-codex/persist-c/r69_rank_defs.lean:154,139,142` |
| the `blank` rank claim | `scratch-codex/persist-c/Round140RankUsedFiniteWindowGate.lean:36` (claim), `:104` (W=14), `:107` (B=3), `:219` (`r140_window_sharp`) |

---

## 2. Item 1 — the `m86` zero set, and the class count it kills

### 2.1 Every horizon, no sampling

`m86 t` for `t = 4..200` (head of the table; the full 197 values are printed by
the script, eight per line):

```
    4:0      5:2      6:2      7:4      8:4      9:6     10:6     11:8
   12:8     13:10    14:10    15:12    16:12    17:14    18:14    19:16
   ...
  199:196  200:196
```

```
ZERO SET on the family domain t >= 4        : [4]
ZERO SET on t = -20..200 (boundary probe only): [3, 4]
`m86 t = 0  <=>  t = 4` as a sentence about t in 4..200 : TRUE
`m86 t = 0  <=>  t = 4` as a sentence about EVERY integer  : FALSE
```

**The empty window is `{4}`. The sentence `m86 t = 0 ⟺ t = 4` is TRUE on the
domain the Lean code actually quantifies over (`4 ≤ t`, carried by every lemma
in `CaseI86`/`CaseI90`/`CaseI91`) and FALSE as a statement about ℤ**, because
`m86 3 = 0` as well: Lean's Euclidean `(3-1)/2 = 1`, so `2·1 − 2 = 0`. A
census that only enumerated `t ≥ 4` would have reported the sentence as
unqualifiedly true; it is not, and the `4 ≤ t` hypothesis is load-bearing rather
than cosmetic. (Also verified: `m86 t ≥ 2` for every `t` in 5..200.)

### 2.2 The count of classes `h2` empties, per zero horizon

Exact solution counts of every one of the 72 `pred90` clauses were computed for
every `t` in 4..200, over `0 ≤ L ≤ cap86 t`, scanning each clause's own band
(`[k0·b, k0·b + b − 1] ∩ [0, cap86 t]`):

```
N/b2/#16         1     2     2     2  -
N/b3/#17         1     2     2     3  -
N/b3/#18         0     1     1     3  [4]      <-- the (5,123,true) class
...
W/b2/#16         0     1     1     2  [4]      <-- the (5,79,false) class

classes EMPTY at t = 4 : 2  ['N/b3/#18', 'W/b2/#16']
classes EMPTY at t = 5 : 0
#{classes empty at t} for every t in 4..200 (only non-zero): {4: 2}
ALL (class, t) pairs with an empty solution set:
  [('N/b3/#18', 4), ('W/b2/#16', 4)]
classes whose hypothesis set mentions the m86 window at all (parsed): 71/72
classes whose window is literally `o <= m86 t - 1` : 1/72
`{t : some class is empty at t}`   = [4]
`{t : m86 t = 0}` on the same range = [4]
```

So, for the single zero horizon `t = 4`:

* **2 classes are UNSATISFIABLE** — `N/b3/#18` and `W/b2/#16`;
* 71 of 72 clauses *mention* `m86 t` in some atom, so at a zero horizon 71
  classes read a degenerate window, but degeneracy only becomes emptiness where
  the window is the *whole* feasible set (`o ∈ [t, t+m]` for band 3, `o ∈
  [0, m−1]` for band 2);
* **at no other `t` in 4..200 is any class empty**, and
  `{t : some class is empty} = {t : m86 t = 0}` holds at every one of the 197
  horizons (that equivalence is an assertion, and the mutant control below
  shows it can fail).

Cross-check of round 30's two closed forms, recomputed from the parsed clauses
(not assumed): `N/b3/#18` count `= (m86 t + 1)//2` and `W/b2/#16` count
`= m86 t // 2` at every `t` in 4..200 — 0 exceptions.

---

## 3. Item 2 — family 18 (q = 8)

### 3.1 The file landed mid-run, so it is the authority

`scratch-codex/persist-d/CaseI95EighteenthFamilyPrefix.lean` did **not** exist
when this lane started; it appeared at 09:58 during the run (892 lines,
md5 `9534d5dbcbf5d8a26d687ef4660c702b`). The script handles both cases and, on
today's bytes, reports:

```
THE FILE LANDED, so it is the AUTHORITY (read, not extrapolated)
  a95    line 61    10 * t - 1
  b95    line 62    9 * t - 1
  m95    line 63    2 * ((t - 1) / 2) - 2
  cap95  line 64    28 * t - 3 + m95 t
  k95    line 67    if L ≤ 9 * t - 2 then 0 else if L ≤ 18 * t - 3 then 1 else if L ≤ 27 * t - 4 then 2 else 3
  o95    line 74    L - k95 t L * b95 t
```

### 3.2 What was *extrapolated* before the file existed, and the check that it agreed

The brief's fallback — carry the **differential pattern of family 16 `m84` and
family 17 `m86`** — was computed first, and is still computed every run:

* `m84` (parsed, `CaseI84SixteenthFamilyPrefix.lean:60`) is
  `2 * ((t - 1) / 2) - 2`, i.e. **identical to `m86`**; the difference
  `m86 t − m84 t` is **0 at every `t` in 4..200**. So the ladder's difference for
  `m95` is 0 and `m95 t = m86 t` — **EXTRAPOLATED**.
* The cap ladder, read off four parsed bodies: `cap80 = 16t−3+m` (q=4),
  `cap82 = 19t−3+m` (q=5), `cap84 = 22t−3+m` (q=6), `cap86 = 25t−3+m` (q=7) —
  coefficient `3q+4`, successive differences `[3,3,3]` ⟹ q=8 coefficient **28**
  ⟹ `cap95 t = 28t − 3 + m95 t` — **EXTRAPOLATED**.
* The `(a,b)` pair is not extrapolated at all any more: the ladder rule is
  **parsed** from `FamilyLadderRegistry.lean:68`
  (`a = (n−8)t − 1`, `b = (n−9)t − 1`), and `n = 18` gives
  `(a,b) = (10t−1, 9t−1)`; the difference-carry `a95 = a86 + (a86 − a84)` and
  `b95 = b86 + (b86 − b84)` reproduces it at every `t` in 4..200.

Every extrapolated number agrees with the landed file at **every** `t` in
4..200 (`the extrapolation agrees with the file at every t in 4..200 : YES`).
That agreement is itself an assertion in the suite.

### 3.3 The `m95` zero set and the forced horizon

```
m95 zero set on t = 4..200 : [4]
m95 zero set on t = -20..200 : [3, 4]
family-18 FORCED minimum t (first horizon with a non-empty m95 window, t >= 4) : 5
m95 at t = 4,5,6 : [0, 2, 2]   cap95 at t = 4,5,6 : [109, 139, 167]
```

**`FAM18_TMIN = 5`**, and `m95` inherits exactly family 17's boundary behaviour,
including the spurious `t = 3` zero (again killed by the standing `4 ≤ t`).

### 3.4 … but the 12 published family-18 clauses are NOT empty at `t = 4`

This is the honest counterweight to `FAM18_TMIN = 5`. The family-18 module
published so far is a **prefix** table of **12** `Bool` clauses
(`clauseE/W/N/S_b1_r*`), *all in band 1*, each of the shape
`k95 t L = 1 ∧ j·t ≤ o ∧ o ≤ m95 t + 1 + j·t` (lines 238–262). The module says
so itself: "the parity refinement used in the full CaseI82 table is
intentionally omitted; this module counts clauses, it does not claim closure".
My census over those 12:

```
horizons at which some published clause is EMPTY : []      (t = 4..200)
```

i.e. **nothing in the published twelve is empty at `t = 4`** — a band-1 window
`[j·t, m95 t + 1 + j·t]` always contains an offset. The two `t = 4` casualties
of family 17 live in **bands 2 and 3** (`o ≤ m86 t − 1`, and `o ∈ [t, t+m86 t]`),
and those clauses do **not yet exist for q = 8**. So:

* `FAM18_TMIN = 5` is the horizon **the family is forced to by `m95 4 = 0`**, for
  the *full* q = 8 table;
* the *published* prefix table today has forced minimum **4** and an **empty
  window of size 0**;
* **the step from one to the other is an EXTRAPOLATION** from family 17's clause
  shapes and is labelled as such everywhere in the output. Nothing here
  licenses the sentence "family 18 has a class that needs `t = 5`".

### 3.5 A naming trap, measured not argued

The only `m95` that existed on disk *before* today is
`Structural95LowerHalfR7BandSeven.lean:73`, `m95 b = b − d95 b` with
`d95 = 21` — a function of an **offset/board parameter `b`**, giving
`m95 44 = 23`, `m95 49 = 28` (the file's own prose table: `b = 35 ↦ 14`,
`b = 49 ↦ 28`). The family-prefix depth is a function of **`t`**, giving
`m95 5 = 2`. Same name, different quantity, different argument. Any future
delegate that greps `m95` and picks the first hit gets the wrong object; that
file is *not* family 18.

---

## 4. Item 3 — the fourth independent path (`succPQ` from scratch)

The brief lists three earlier paths (this lane's Python, the round-30 census,
the Lead's Lean probe). This is a fourth surface that shares no code with any of
them: directions are integers `0..3`, the turn is index arithmetic
(`white → +1`, `black → −1`), the level weight is an explicit case split, and
`succPQ` is expanded step by step. It imports nothing from rounds 28/29/30 and
it does not call `Structural34Q1`.

It is not unanchored either: `Direction.right`/`Direction.left`
(`LangtonsAnt.lean:21,27`) and `lamPQ`'s four arms (`Structural34Q1.lean:46`)
are **parsed** and asserted to agree with the fresh integer implementation
(`right {north:east, east:south, south:west, west:north}`,
`left {north:west, east:north, south:east, west:south}`,
`lam {east:p, north:q, west:-p, south:-q}`).

The archived numbers are **parsed out of the witness files' own prose**, never
remembered (`archived_witness()` raises if a field is missing, and it re-checks
the archived subtraction `123 − 117 = 6`, `79 − 2·39 = 1`).

### 4.1 `(t, L, c) = (5, 123, true)` at heading `.north` — `CaseI93:50–56`

```
a86 5 = 44              (p)
b86 5 = 39              (q)
m86 5 = 2               cap86 5 = 124
k86 5 123 = 3           o86 5 123 = 6   (band 3: L in [117, 155])
turn True .north = .west   (index 0 -> 3)
lamPQ 44 39 .west = -44
succPQ 44 39 (123, .north) True = (123 + -44, .west) = (79, .west)
the six atoms (t = 5, L = 123, c = True, band 3):
  k86 t L = 3                            T
  t <= o  (5 <= 6)                       T
  o <= t + m86 t  (6 <= 7)               T
  (o + t) % 2 = 1  (11 % 2)              T
  0 <= 79                                T
  79 <= cap86 5 = 124                    T
```

### 4.2 `(t, L, c) = (5, 79, false)` at heading `.west` — `CaseI94:48–54`

```
a86 5 = 44              (p)
b86 5 = 39              (q)
m86 5 = 2               cap86 5 = 124
k86 5 79 = 2            o86 5 79 = 1    (band 2: L in [78, 116])
turn False .west = .north   (index 3 -> 0)
lamPQ 44 39 .north = 39
succPQ 44 39 (79, .west) False = (79 + 39, .north) = (118, .north)
the six atoms (t = 5, L = 79, c = False, band 2):
  k86 t L = 2                            T
  0 <= o  (0 <= 1)                       T
  o <= m86 t - 1  (1 <= 1)               T
  o % 2 = 1  (1 % 2)                     T
  0 <= 118                               T
  118 <= cap86 5 = 124                   T
```

**No conflict.** Every archived number (`a = 44`, `b = 39`, `m = 2`,
`cap = 124`, `k = 3/2`, `o = 6/1`, successor `79/.west` and `118/.north`)
is reproduced independently, and all six class atoms hold in the fresh
recomputation. Teeth: turning the *wrong* way at `(5,79,false)` gives
`79 − 39 = 40`, not `118` — the check can fail, so it is not decoration.

---

## 5. Item 4 — `Round140` / `Round141`

`rUsedUpTo` **was located**, so this check is not skipped:
`scratch-codex/persist-c/r69_rank_defs.lean:154`
`def rUsedUpTo (s : State) (N : Nat) : Nat := EupTo s N + 1 - VupTo s N`,
with `VupTo` `:139` and `EupTo` `:142` (first-visit / first-traversal
representatives). A fresh ant (`blank` = all-white board, `pos = (0,0)`,
`dir = north`, `LangtonsAnt.lean:260`) is simulated and the deduplicated
vertex/edge counts are recomputed:

```
   N     V     E  rank
  12    10    11     2
  13    10    12     3   <== round 140 publishes 3 here
  14    10    12     3   <== round 140 publishes 3 here
  15    10    13     4   <== round 140 publishes 4 here

recomputed here            : (3, 3, 4)  (N = 13, 14, 15)
claimed by Round140        : (3, 3, 4)  (N = 13, 14, 15)  <- Round140RankUsedFiniteWindowGate.lean:36
r140_window_sharp (W + 1 = 15) claims rank 4  <- line 219
AGREEMENT: yes, 3 / 3 / 4 in both
rank at N = 12 (just below the published interval): 2
```

`3, 3, 4` is confirmed, the `W = 14` / `B = 3` window is confirmed to hold
(`rUsedUpTo blank N ≤ 3` at every `N` in 0..14), and the `[13, 14]` interval is
shown not to be padded (`N = 12` is rank 2). Control: `N = 15` is rank 4, not 3,
so the claim is falsifiable.

**Round 141** (the round-30 `persist-bprime` 141 surface) publishes **nothing on
the `rUsedUpTo` axis**, and this is asserted by grepping the two files, not
assumed:

```
scratch-codex/persist-bprime/B141PortVoltageLowerBoundMaster.lean  md5 99be53dc3647  357 lines
  mentions `rUsedUpTo`: False   mentions `blank`: False
scratch-codex/persist-bprime/BP141EvenAttainmentWordProbe.lean     md5 b1f4fbb7244d  268 lines
  mentions `rUsedUpTo`: False   mentions `blank`: False
```

Its numerals (`w208_winding = 6`, `w208_northCount = 50`,
`turnVoltage … .north = 6`, `… .east = 10`, `tailVoltageMax = 10`,
`tailVoltageSlack = 2`) live in the BP139/BP140 port-voltage system, are quoted
here **verbatim from the file**, and are **NOT recomputed** by this lane.

---

## 6. Raw-output summary (verbatim excerpts of `--all`)

Section (0)–(1) — the parsed definitions:

```
   def      line  arity  body as read
   a86      59    1      9 * t - 1
   b86      60    1      8 * t - 1
   m86      61    1      2 * ((t - 1) / 2) - 2
   cap86    62    1      25 * t - 3 + m86 t
   k86      65    2      if L ≤ 8 * t - 2 then 0 else if L ≤ 16 * t - 3 then 1 else if L ≤ 24 *...
   o86      72    2      L - k86 t L * b86 t
   X86      76    3      if o ≤ m86 t + 1 then 8 * o - 8 * m86 t - 1 else if o ≤ t - 1 then (if...
   c86      87    3      if o ≤ m86 t + 1 then -(9) * o + 9 * m86 t - 2 else if o ≤ t - 1 then ...
   phi86    98    2      (X86 t (k86 t L) (o86 t L), k86 t L + c86 t (k86 t L) (o86 t L))
```

Section (2)–(3) — the empty window and the census summary:

```
ZERO SET on the family domain t >= 4        : [4]
ZERO SET on t = -20..200 (boundary probe only): [3, 4]
`m86 t = 0  <=>  t = 4` as a sentence about t in 4..200 : TRUE
`m86 t = 0  <=>  t = 4` as a sentence about EVERY integer  : FALSE
classes EMPTY at t = 4 : 2  ['N/b3/#18', 'W/b2/#16']
#{classes empty at t} for every t in 4..200 (only non-zero): {4: 2}
classes whose hypothesis set mentions the m86 window at all (parsed): 71/72
```

Section (4) — family 18, as quoted in §3.

Section (8) — the controls, verbatim:

```
parser rejects 8 of 8 malformed expressions:
  ['1 +', '(1, 2', 'if', '1 2 )', '-', '1 ≤', '8 * nosuchfn t', '1 + + 2 +']
emod(-1,2) = 1 (not -1)   ediv(-1,2) = -1   ediv(-3,2) = -2
MUTANT A: `m86 t` with its trailing `- 2` changed to `- 3`
  its zero set on 4..200 is []; the unmutated one is [4].
  classes empty at each probed horizon: {4: 11}
MUTANT B: `cap86 t` with `+ 1` appended.  The derived identity `cap86 t = 3b+t+m`
  now fails at 197 of 197 horizons, so the identity check has teeth.
```

(`MUTANT A` is the important one: shifting `m86` by one character moves the
horizon set at which classes are empty from `{4: 2}` to `{4: 11}`, so the
certificate is not a tautology. `MUTANT B` shows the identity check fails when
`cap86` moves, so an error in `cap86` cannot slip through.)

Section (10) — the verdict:

```
assertions: 57 PASS / 57 total  (47 positive, 10 negative/control)

FILE=scripts/fam_census_round31.py LANE=F9 EMPTY_T={4} FAM18_TMIN=5 md5=1b604fd5a3bb0a6571506c25dcf6f576
NOTE: EMPTY_T is {4} on the family domain t >= 4; over ALL integers the m86 zero set is [3, 4].
TIER: EVIDENCE.  Nothing here enters the Lean trust base.
```

---

## 7. What this round does **not** claim

1. **No proof.** No `forall` is established by any table here. A finite census
   can refute a universal statement; it cannot prove one.
2. **No Lean correctness judgement.** No module was compiled, no `.olean` read,
   no `#print axioms` run, and no `.lean` file was modified. Nothing here says
   `CaseI93`/`CaseI94`/`CaseI86`/`CaseI90`/`CaseI91`/`CaseI95` are right — only
   that their *literal text* says what this report says it says.
3. **`cap86` is an input, not a result.** The census window is
   `0 ≤ L ≤ cap86 t` with `cap86` taken from the `.lean` text. `cap86` itself is
   (per earlier rounds) BFS-derived evidence, not a theorem; an error there
   would move every count in §2 with it. Same for `cap95`.
4. **The window is `t = 4..200` and `L ∈ [0, cap86 t]`.** Nothing is claimed for
   `t > 200`, for `t < 4` (where the tables are not meant to apply), or for `L`
   outside the window.
5. **Family 18 is a prefix, not a family.** The `m95` formula is *read*
   (`CaseI95…:63`), but the q = 8 clause table does not exist: only 12 band-1
   clauses are published, none of them is ever empty, and **"which family-18
   class needs `t = 5`" is an EXTRAPOLATION** from family 17's clause shapes.
   `FAM18_TMIN = 5` is the forced horizon of the *full* table; the published
   prefix table's forced horizon is 4. 族 18 未证明，不计入族账.
6. **The two witnesses are recomputed, not re-proved.** The kernel content of
   `(5,123,true)` and `(5,79,false)` belongs to the lanes that own those files.
7. **`rUsedUpTo blank 13/14/15` is recomputed and agrees with `Round140`** — but
   the Lean side of Round 140 is not re-checked, and no claim is made about the
   other three reference words (`singleBlack`, `twoBlack`, `twoBlackDiag`).
8. **The Round-141 numerals are quoted, not recomputed.** They are outside this
   lane's `rUsedUpTo` axis.
9. **`m86 t = 0 ⟺ t = 4` holds only on `t ≥ 4`.** Over ℤ the zero set is `{3, 4}`.
   Any write-up that drops the `4 ≤ t` hypothesis is refuted by this run.

---

## 8. Handoff notes for the next round

* If `CaseI95EighteenthFamilyClasses.lean` (or a `CaseI96…Extend`) lands, the
  script picks it up automatically and the family-18 half of §3 upgrades from
  "prefix census" to the family-17 treatment. Nothing needs editing.
* The one number worth re-checking by an independent path: the **71 vs 2** split
  in §2.2. It says the `t = 4` emptiness is not "everything that needs the
  window", it is exactly two clauses whose feasible `o`-set *is* the window.
  A second implementation of the clause census (round 28's `solve_L` machinery)
  should reproduce 2, not 71.
* `FamilyLadderRegistry.lean:68` is the authority for `(a,b)` per family index;
  `Structure95LowerHalfR7BandSeven.lean:73` is a **different** `m95`. Do not
  reconcile them — they are different objects.
