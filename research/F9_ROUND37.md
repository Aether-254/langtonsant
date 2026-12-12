# Round 37 / lane F9 — `|cutFree n L|` re-derived on two disjoint paths, the `n = 8, L = 12` deficit per live width, the family-19 partition measured three ways, and a fourth CaseI-witness path

**TIER: EVIDENCE — external exact computation, not a theorem.**

Nothing below is a Lean theorem, nothing entered the trust base, and **no
`.lean` file was written, compiled, modified, imported or invoked** by this lane:
no `lake build`, no `#print axioms`, no `.olean` read or opened, no
`SingleBlackEarly` / `SingleBlackFull` touched. Every number is a measurement of
either the literal source **text** (plain `open(..., "r")`) or an independently
written exact-integer recomputation. This lane owns exactly two files:

* `scripts/fam_census_round37.py`
* `research/F9_ROUND37.md` (this note)

`fam_census_round3[0-6].py` and `scripts/gate_round3*.py` were **not** modified,
**not** imported and **not** copied: the two enumerators below share no code
with each other, let alone with earlier lanes.

```
cd /root/langtonsant
python3 scripts/fam_census_round37.py --all        # full report + controls
python3 scripts/fam_census_round37.py --selftest   # controls only
python3 scripts/fam_census_round37.py --quiet      # verdicts only
python3 scripts/fam_census_round37.py              # summary
```

Observed:

```
SELFTEST_PASS=59/59          (positive 34/34, negative controls 25/25)
AXIS SEMANTICS/CUTFREE2/DEFICIT/N5CLOSED/PARTITION/EMPTY/WITNESS4 : MATCH (7/7)
TIER: EVIDENCE.  Nothing here enters the Lean trust base.
```

Two consecutive `--all` runs and two consecutive `--selftest` runs are
**byte-identical** (`cmp` clean; §7).

---

## 0. Answers in one screen

| # | question | measured answer | status |
| :-- | :--- | :--- | :--- |
| 1a | enumerator A (the `MatchAt` route) — does it implement the source semantics? | 18/18 source-text patterns re-checked (`cnt`, `ones`, `sgn`, `Width`, `MatchAt` ×5, `pref` ×2, `prefBlock`, `CutFreeBelow` ×3, `a296_evOd`, `a296_toBlock`, `a296_cutFreeBelowDec`); four DISTINCT rows, four linear equations | EXACT |
| 1b | enumerator B (half-balance, `MatchAt`-free) | `k ≤ |ev| ∧ k ≤ |od| ∧ cnt(ev[:k]) = cnt(od[:k]) = k/2`, evaluated with `collections.Counter` | EXACT |
| 1 | do they agree? | **yes**, table *and* per word: `8191/8191` words at `n = 5`, `8191/8191` at `n = 8` | MATCH |
| 1 | `\|cutFree 5 L\|`, `L = 0..12` | `1,2,4,8,12,24,48,96,172,344,688,1376,`**`2752`** | MATCH |
| 1 | `\|cutFree 8 L\|`, `L = 0..12` | `1,2,4,8,12,24,48,96,172,344,688,1376,`**`2576`** | MATCH |
| 2 | exclusive (smallest-matched-width) counts at `n = 8, L = 12` | `k=2 → 1024`, `k=4 → 320`, `k=6 →` **`176`** | MEASURED |
| 2 | unions | `{2,4} → 1344 = 4096 − 2752`; `{2,4,6} → 1520 = 4096 − 2576` | MEASURED |
| 2 | `2752 − 2576 = 176`? | **yes**, and `176` **is** the width-6 exclusive count — the deficit has exactly one contributor | MATCH |
| 2 | the same decomposition at `L = 9/10/11` | exclusive `k=6` is `0 / 0 / 0` there (and `176` at `L = 12`), so the deficit is `0` at those lengths | MEASURED |
| 2 | closed-form (binomial) cross-check of all of it | matched `2/4/6 = 1024/576/400`, intersections `256/144/144/64`, exclusive `1024/320/176` — **no enumeration used** | MATCH |
| 3 | `n = 5, L = 12` | **2752**; closed form `172·2^(L−8)` holds for `L = 8..14` (7/7) | MATCH |
| 4 | family-19 partition | **88 = 20 (band 0) + 40 (band 1) + 24 (band 2) + 4 (band 3)**, each part measured three independent ways, never by subtraction | MEASURED |
| 4 | empty at `t = 4`, per band | band 0: none; band 1: none; band 2: **`clauseW_b2`**; band 3: **`clauseN_b3_B`** | MEASURED |
| 4 | empty at `t = 5`, per band | **none, in any band (0/0/0/0)** | MEASURED |
| 4 | `CaseI101`'s 28 + 26 archived witnesses | all re-checked true here, and my **minimal** witness equals the archived numeral in **54/54** cases; its 28 bodies are `CaseI99`'s bodies verbatim | MATCH |
| 4 | is the emptiness scan complete, or horizon-bounded? | **complete**: every clause's own offset upper bound gives `max L ≤ cap99(t)+3` (`90/121/154/185` vs `93/124/157/188` at `t = 3..6`) | ATTESTED |
| 5 | fourth path, `(5, 79, false)` | card(4) = 0 by an **empty interval**, card(5) = 1; invert `o = 1` → `L = 2·39 + 1 = 79`; successor `(79,west,false) → (118,north)` | DERIVED |
| 5 | fourth path, `(5, 123, true)` | card(4) = 0 by a **parity-mismatched singleton**, card(5) = 1; invert `o = 6` → `L = 3·39 + 6 = 123`; successor `(123,north,true) → (79,west)` | DERIVED |
| 5 | the same machinery on family 19 | `o = 1 → 99`, `o = 6 → 153` — reproducing `CaseI101`'s two numerals from the other direction | MATCH |
| + | UNVERIFIED here | `n ∉ {5,8}`, `L > 14` (n = 5) / `L > 12` (n = 8), `t > 200`, `band ∉ {0,1,2,3}` | labelled |

**One-line verdict.** Round 36's Front-A table is **reproduced on two routes
that share no code**, and the `176` deficit is **fully explained and exactly
matched** by one thing: at `L = 12` the width-6 arm becomes readable for the
first time and excludes `176` words that widths 2 and 4 left alive. All three
exclusive counts `1024 / 320 / 176` are binomials (§2.3), so the decomposition
is not an artefact of any enumerator.

---

## 1. Deliverable 1 — two independent enumerators of `|cutFree n L|`

### 1.1 What the objects are (read out of the source, not remembered)

The transport and the decision are fixed by five definitions spread over five
files. This lane does **not** transcribe them; it extracts each body as text and
pattern-checks the sentence it implements, so a moved source byte is a loud
`MISS` (and `--selftest` fails), never a silent quirk:

| def | file | pattern that must occur in the body | what it fixes |
| :-- | :-- | :-- | :-- |
| `cnt` | `A219Parity` | `| b :: t => (if b then 1 else 0) + cnt t` | black-count of a bit list |
| `ones` | `A219Parity` | `(cnt r.ev : Int) + (cnt r.od : Int)` | blacks in a row |
| `sgn` | `A219Parity` | `(cnt r.od : Int) - (cnt r.ev : Int)` | `od` **minus** `ev` |
| `Width` | `A219Parity` | `(r.ev.length : Int) = M ∧ (r.od.length : Int) = M` | both halves have `M` columns |
| `MatchAt` | `A219Parity` | `B0.ones = M + B3.sgn`, `B1.ones = M + B2.sgn`, `B2.ones = M - B0.sgn`, `B3.ones = M - B1.sgn` (+ four `Width M Bk`) | the four linear equations |
| `pref` | `A234AllEightN8Survivors` | `r.ev.take k`, `r.od.take k` | prefix = **take** (so `Width k` fails when `k` exceeds a half) |
| `prefBlock` | `A243ArbitraryEvenTowerFamilies` | `(A234.pref B.1 k, A234.pref B.2.1 k, A234.pref B.2.2.1 k, A234.pref B.2.2.2 k)` | component order `0,1,2,3` |
| `CutFreeBelow` | `A295CutFreenessWidthStructure` | `1 ≤ k`, `k < n`, `(prefBlock B k).2.2.2` | `k = 1 .. n−1`, four rows passed in order |
| `a296_evOd` | `A296CutFreeSurvivorType` | `b0 :: ev, b1 :: od` | `ev = c₀c₂c₄…`, `od = c₁c₃c₅…` |
| `a296_toBlock` | `A296CutFreeSurvivorType` | `(r, r, r, r)` | four **identical** rows |
| `a296_cutFreeBelowDec` | `A296CutFreeSurvivorType` | `(List.range n).all` | the same `k`-range, decided |

Route A (`cutfree_direct`) then builds a real `Block`, keeps **four distinct row
objects**, prefixes all four, and evaluates `Width k` plus the four match
equations row by row. It uses `MatchAt` and nothing else.

### 1.2 Route B — the half-balance criterion, derived by hand

For the uniform transport `a296_toBlock w = (r,r,r,r)` with
`r = (ev, od)` and `|ev| = ⌈L/2⌉`, `|od| = ⌊L/2⌋`, put for a width `k` prefix

```
e = cnt(ev[:k]),  o = cnt(od[:k]),  M = k.
```

All four rows are the same row, so `B0 = B1 = B2 = B3 = r` and

```
B0.ones = B1.ones = B2.ones = B3.ones = e + o,
B0.sgn  = B1.sgn  = B2.sgn  = B3.sgn  = o − e .
```

Substituting into the four `MatchAt` equations:

```
B0.ones = M + B3.sgn   ⟺  e + o = k + (o − e)  ⟺  2e = k
B1.ones = M + B2.sgn   ⟺  e + o = k + (o − e)  ⟺  2e = k      (same equation)
B2.ones = M − B0.sgn   ⟺  e + o = k − (o − e)  ⟺  2o = k
B3.ones = M − B1.sgn   ⟺  e + o = k − (o − e)  ⟺  2o = k      (same equation)
```

so `MatchAt k` collapses to **`2e = k` and `2o = k`**, plus `Width k`, i.e.

```
k ≤ |ev|   ∧   k ≤ |od|   ∧   cnt(ev[:k]) = cnt(od[:k]) = k/2 .        (★)
```

Three consequences, all used below and all measured rather than assumed:

* `2e = k` with `k` **odd** has no integer solution, so **odd widths never
  match** — at `L = 12` the widths `1, 3, 5, 7` match `0` words (measured).
  Only `k = 2, 4, 6` can fire for `n = 8`, and only `k = 2, 4` for `n = 5`.
* a match is visible only at a **complete column**, so `k ≤ ⌊L/2⌋`; hence no
  width-6 match can exist below `L = 12`, which is exactly why `n = 8` and
  `n = 5` agree through `L = 11`.
* matching at `k` implies matching at every larger readable width (adding two
  columns with one black each keeps balance), so "excluded by width `k` alone"
  is well defined as *smallest matched width*.

Route B (`cutfree_balance`) implements (★) with `collections.Counter` on the two
prefix slices. It never mentions `MatchAt`, `ones`, `sgn` or `Width`.

### 1.3 The two tables — identical

```
n = 5  route=direct    1,2,4,8,12,24,48,96,172,344,688,1376,2752
n = 5  route=balance   1,2,4,8,12,24,48,96,172,344,688,1376,2752
n = 8  route=direct    1,2,4,8,12,24,48,96,172,344,688,1376,2576
n = 8  route=balance   1,2,4,8,12,24,48,96,172,344,688,1376,2576
PER-WORD agreement, n = 5: 8191 / 8191 words      (all L = 0..12)
PER-WORD agreement, n = 8: 8191 / 8191 words
TABLES AGREE (n in {5,8}, L = 0..12): True
n = 8 and n = 5 identical for L <= 11: True ; differ at L = 12: 2576 vs 2752
```

There is **no disagreement to print**. Had there been one, the script prints
both tables, the offending `(n, L, word)` triples and a `*** DISAGREEMENT ***`
banner, and exits 1; that branch is exercised by the negative controls on the
reader and by the `n=8 ≠ n=5` assertions, so the comparison is not vacuous.

---

## 2. Deliverable 2 — where the `176` comes from, per live width

### 2.1 The measurement (`L = 9..12`, `n = 8`)

"exclusive" = number of length-`L` words whose **smallest** matched width is
`k`; "matched-at" = number matched **at** `k` (whether or not an earlier width
already matched). Words: `2^L`.

```
L =  9  words= 512  exclusive k=2: 128 k=4:  40 k=6:   0 | matched-at k=2: 128 k=4:  72 k=6:   0
        union{2,4}= 168 -> |cutFree 5 L|= 344 ; union{2,4,6}= 168 -> |cutFree 8 L|= 344
L = 10  words=1024  exclusive k=2: 256 k=4:  80 k=6:   0 | matched-at k=2: 256 k=4: 144 k=6:   0
        union{2,4}= 336 -> |cutFree 5 L|= 688 ; union{2,4,6}= 336 -> |cutFree 8 L|= 688
L = 11  words=2048  exclusive k=2: 512 k=4: 160 k=6:   0 | matched-at k=2: 512 k=4: 288 k=6:   0
        union{2,4}= 672 -> |cutFree 5 L|=1376 ; union{2,4,6}= 672 -> |cutFree 8 L|=1376
L = 12  words=4096  exclusive k=2:1024 k=4: 320 k=6: 176 | matched-at k=2:1024 k=4: 576 k=6: 400
        union{2,4}=1344 -> |cutFree 5 L|=2752 ; union{2,4,6}=1520 -> |cutFree 8 L|=2576
DECOMPOSITION 2752 - 2576 = 176  vs  exclusive k=6 = 176  -> MATCH
k=6 alone at L = 9/10/11/12: 0 / 0 / 0 / 176
```

So at `n = 8, L = 12`:

| width `k` | excluded by `k` alone | running union |
| :-: | --: | --: |
| 2 | **1024** | 1024 |
| 4 | **320** | 1344  (= `4096 − 2752`, `n = 5`) |
| 6 | **176** | 1520  (= `4096 − 2576`, `n = 8`) |
| 1,3,5,7 | 0 (odd widths cannot match, §1.2) | 1520 |

`2752 − 2576 = 176 = ` exclusive(6). **The deficit is a single-width effect
with no interaction term**: the width-6 arm excludes 176 words that widths 2
and 4 both miss. At `L = 9/10/11` the same term is 0, so the deficit is 0 there
(`344/688/1376` both sides) — the width-6 arm is simply not readable yet
(`6 > ⌊L/2⌋`).

### 2.2 Why 176, arithmetically

With `m = L/2 = 6` columns per half and free choice of the remaining bits:

```
matched(2) = (C(2,1)·2^4)^2 = 1024        matched(4) = (C(4,2)·2^2)^2 = 576
matched(6) = (C(6,3)·2^0)^2 = 400
matched(2)∩matched(4) = (2·2·2^2)^2 = 256          (measured: 256)
matched(2)∩matched(6) = (C(2,1)·C(4,2))^2 = 144
matched(4)∩matched(6) = (C(4,2)·C(2,1))^2 = 144
matched(2)∩matched(4)∩matched(6) = (2·2·2)^2 = 64
exclusive(2) = 1024
exclusive(4) = 576 − 256               = 320
exclusive(6) = 400 − (144 + 144 − 64)  = 176        ← the deficit
```

The script computes exactly this closed form (nested binomials, `math.comb`,
`4^(m−k)` for the free bits) and asserts it equals the enumerated numbers
(`--all` prints both; 2 POS controls). So `176` is confirmed by a route with
**no word enumeration in it at all**.

### 2.3 Consequence for the reading of the table

`n = 8` differs from `n = 5` exactly when the width-6 arm becomes readable,
i.e. at `L = 2·6 = 12`, and it differs by the width-6 exclusive count. Any
`n = 8` claim below `L = 12` is an `n = 5` statement in disguise; at `L = 12`
the honest densities are `2576/4096 = 0.62890625` and `2752/4096 = 0.671875`.

---

## 3. Deliverable 3 — the `n = 5` side, from this lane's own code

```
n = 5, L = 0..14 (balance route): 1,2,4,8,12,24,48,96,172,344,688,1376,2752,5504,11008
closed form 2^L / 12·2^(L-4) / 172·2^(L-8): the same 15 numbers
closed-form check L = 8..14: True
```

`172·2^(L−8)` holds at every `L = 8..14` (7/7). `L = 12 → 2752` and
`L = 12 → 172·2^4 = 2752`, so the round-36 number is reproduced from both a
raw enumeration and from the closed form, on a route that does not use
`MatchAt`. `L > 14` is **UNVERIFIED** here.

---

## 4. Deliverable 4 — the family-19 clause table and its partition

### 4.1 The partition, measured three ways (never by subtraction)

`CaseI99Family19Q9ClauseTable.lean` is parsed: every `def clause*(t L : Int) :
Bool := decide (...)` body becomes a structured record (conjunct list; band read
off the *unique* `k99 t L = b` conjunct), and the four `*Clauses99` list bodies
are parsed as name lists.

```
clauses parsed out of CaseI99: 88        (file order == list order: True)
per band, from the parsed clause RECORDS: 0:20  1:40  2:24  3:4   (sum 88)
per band, from the four LIST BODIES     : 0:20  1:40  2:24  3:4   (sum 88)
partition asserted: 88 = 20 + 40 + 24 + 4 -> True
per heading x band: eastClauses99 -> {0:0, 1:9,  2:10, 3:2}
                    northClauses99-> {0:0, 1:11, 2:10, 3:2}
                    westClauses99 -> {0:10,1:10, 2:1,  3:0}
                    southClauses99-> {0:10,1:10, 2:3,  3:0}
CaseI101 own band lists: band2 = 24, band3 = 4 ; its own `= 28` and `= 28`
non-band-1 count (= the brief's literal `band23 = 48`): 48
```

**The measured quadruple is `(20, 40, 24, 4)`** — each part counted directly
from (i) the parsed records, (ii) the four list bodies, (iii) for bands 2 and 3,
`CaseI101`'s own `band2Clauses` / `band3Clauses` lists and its `ci101_band23_clause_count = 28`.
`48` is the **non-band-1** count (`88 − 40`), which is what the brief's
`band23 = 48` can only mean: bands 2+3 are `28`, band 0 supplies the other `20`.
That correction is asserted (`NEG` control), not glossed.

### 4.2 Emptiness per band at `t = 4` and `t = 5`

Each clause is decided by evaluating its own parsed conjuncts (Lean `Int`
semantics: `a/b = ⌊a/b⌋`, `a % b ≥ 0`) over `L` in its own band interval.

```
t = 3  band 0: 0 empty | band 1: 0 | band 2: 1 ['clauseW_b2'] | band 3: 1 ['clauseN_b3_B']
t = 4  band 0: 0 empty | band 1: 0 | band 2: 1 ['clauseW_b2'] | band 3: 1 ['clauseN_b3_B']
t = 5  band 0: 0 empty | band 1: 0 | band 2: 0               | band 3: 0
t = 6  band 0: 0 empty | band 1: 0 | band 2: 0               | band 3: 0
EMPTY AT t = 4 (all bands): ['clauseN_b3_B', 'clauseW_b2']    (count 2, in bands 3 and 2)
EMPTY AT t = 5 (all bands): []                                (count 0)
```

`t = 3` behaves like `t = 4` (`m99 3 = m99 4 = 0`), so the "`min_t = 3`" reading
of the table is refuted here as well — the same two clauses, the same reasons.

**The scan is complete, not horizon-bounded.** Every clause bounds its offset
`o` above by a function of `t` alone, so the clause itself gives the a-priori
cap `L ≤ band·b99(t) + bound(t)`; measured over all 88 clauses:

```
max over clauses of that cap:  t=3 -> 90  t=4 -> 121  t=5 -> 154  t=6 -> 185
scan horizon cap99(t)+3     :  t=3 -> 93  t=4 -> 124  t=5 -> 157  t=6 -> 188
complete: {3: True, 4: True, 5: True, 6: True}
```

so "`clauseW_b2` has no witness at `t = 4`" is a statement about **all**
integers `L`, not about a scanned window. (This is the one place where this lane
improves on a mere scan.)

### 4.3 Cross-check against `CaseI101`'s kernel sweep

`CaseI101Family19Band23KernelSweep.lean` restates the 28 band-2/3 clauses and
gives closed numerals for 28 `t = 5` witnesses plus 26 `t = 4` witnesses, and
declares `clauseW_b2` / `clauseN_b3_B` empty at `t = 4`. All of that is parsed
as numerals and re-checked here:

```
t = 4: 26 archived witnesses, all true here: True ; min-witness differs from archived: 0
t = 5: 28 archived witnesses, all true here: True ; min-witness differs from archived: 0
CaseI101 declares empty at t = 4: ['clauseN_b3_B', 'clauseW_b2'] ;
this lane measures empty:        ['clauseN_b3_B', 'clauseW_b2']
CaseI101 clause bodies identical to CaseI99's (28/28): True
```

The **minimal** witness agreeing with the archived numeral in 54/54 cases is the
sharp form of the check (the archiver could have chosen any inhabitant; it
chose the least one). The body-identity check normalises `k101 → k99`,
`m101 → m99` and compares token streams, so the restatement really is verbatim.

---

## 5. Deliverable 5 — a fourth path to `(5, 79, false)` and `(5, 123, true)`

### 5.1 What is input, what is derived (stated plainly)

**Input** (parsed, not remembered): the family-17 atoms `a86 = 9t−1`,
`b86 = 8t−1`, `m86 = 2·((t−1)/2)−2`, `cap86 = 25t−3+m86`, the band chain `k86`,
from `CaseI86SeventeenthFamilyPrefix.lean`; the two forcing classes' *windows*
from the archived hypotheses in `CaseI93` / `CaseI94`.

**Derived here** (no candidate `L` is ever tested against a clause predicate):
the **cardinality** of each class as a closed-form function of `t`, hence the
`t = 4 → t = 5` step; the **unique offset**, hence the witness `L`, by
inversion through the band map; the **successor** by modular direction
arithmetic; and the leg checks against `cap86`.

### 5.2 Step 1 — closed-form cardinality (an AP-parity count, no scan over `o`)

`#{o ∈ [lo, hi] : (o+s) % 2 = p} = ⌊(hi−r)/2⌋ − ⌊(lo−1−r)/2⌋` with
`r = (p−s) mod 2`.

```
class W_b2 (band 2, 0 ≤ o ≤ m86 t − 1, o % 2 = 1):
  t=3: o ∈ [0,−1]  -> card 0   (the INTERVAL is empty)
  t=4: o ∈ [0,−1]  -> card 0   (the INTERVAL is empty)          <-- m86 4 = 0
  t=5: o ∈ [0, 1]  -> card 1   first o = 1
  t=6: o ∈ [0, 1]  -> card 1   first o = 1
class N_b3_B (band 3, t ≤ o ≤ t + m86 t, (o + t) % 2 = 1):
  t=3: o ∈ [3, 3]  -> card 0   (a SINGLETON whose parity fails: (3+3)%2 = 0)
  t=4: o ∈ [4, 4]  -> card 0   (a SINGLETON whose parity fails: (4+4)%2 = 0)
  t=5: o ∈ [5, 7]  -> card 1   first o = 6
  t=6: o ∈ [6, 8]  -> card 1   first o = 7
```

This is the content of "`min_t = 5`", and it shows the step has **two
structurally different** causes: band 2's emptiness at `t = 4` is an *empty
interval* (`m86 4 − 1 = −1`), band 3's is a *non-empty singleton with the wrong
parity*. Neither is a counting accident.

### 5.3 Step 2 — inversion through the band map (`bisect`, not the `if`-chain)

`k86`'s parsed cut chain gives boundaries `[0, 8t−1, 16t−2, 24t−3]`; the band of
a level is `bisect_right(boundaries, L) − 1` (measured to agree with `k86` at
**every** `L = 0..cap86(t)+3`, `t = 3..6`, `0` disagreements). Inverting:

```
W_b2   : o = 1 -> L = 2·b86 5 + 1 = 2·39 + 1 = 79   ; bisected band of 79 = 2 ✓
N_b3_B : o = 6 -> L = 3·b86 5 + 6 = 3·39 + 6 = 123  ; bisected band of 123 = 3 ✓
cap86 5 = 124, so 0 ≤ 79 ≤ 124 and 0 ≤ 123 ≤ 124.
```

### 5.4 Step 3 — the successors, by modular direction arithmetic

`lamPQ`'s four arms are parsed to coefficients `east/north → +1`,
`west/south → −1` (they return `p, q, −p, −q`), and `turn` is parsed to
`if black then d.left else d.right`, implemented as `d ∓ 1 mod 4` on
`north, east, south, west`. No match-arm table is consulted.

```
(123, north, true)  : turn true north = west   -> coefficient −1 -> 123 − 44 = 79,  dir west
( 79, west,  false) : turn false west = north  -> coefficient +1 ->  79 + 39 = 118, dir north
```

Both land inside `[0, cap86 5]` (`79`, `118 ≤ 124`). Teeth: the **wrong** turn
gives `123 + 44 = 167` and `79 − 39 = 40` — both outside the archive's numbers,
so the check can fail.

### 5.5 Step 4 — the archived statements, matched token for token

The archived `h1/h2/h3` of both witnesses are parsed out of the Lean text
(casts stripped), and re-rendered from this lane's own window formulas:

```
case93_N_b3_B (5, 123, band 3):
  h1 archived: (5 : Int) ≤ (123 : Int) - 3 * (8 * (5 : Int) - 1)          tokenMatch=True
  h2 archived: (123 : Int) - 3 * (8 * (5 : Int) - 1) ≤ (5 : Int) + m86 (5 : Int)
  h3 archived: ((123 : Int) - 3 * (8 * (5 : Int) - 1) + (5 : Int)) % 2 = 1 tokenMatch=True
case94_W_b2_A (5, 79, band 2):
  h1 archived: 0 ≤ (79 : Int) - 2 * (8 * (5 : Int) - 1)                   tokenMatch=True
  h2 archived: (79 : Int) - 2 * (8 * (5 : Int) - 1) ≤ m86 (5 : Int) - 1   tokenMatch=True
  h3 archived: ((79 : Int) - 2 * (8 * (5 : Int) - 1)) % 2 = 1             tokenMatch=True
```

### 5.6 Step 5 — the same machinery on family 19 (a free cross-check)

Replacing `b86 5 = 39` with `b99 5 = 49` and keeping the same offsets:

```
W_b2   : o = 1 -> 2·49 + 1 = 99
N_b3_B : o = 6 -> 3·49 + 6 = 153
```

which are **exactly** the two numerals `CaseI101` proves as kernel witnesses
(`ci101_W_b2_t5 = ⟨99, …⟩`, `ci101_N_b3_B_t5 = ⟨153, …⟩`). So the inversion
formula reproduces a *different family's* archived witnesses from the other
direction — an agreement between two lanes that share no code.

---

## 6. What this does **NOT** claim

* **Not a theorem.** Everything here is external exact computation.
* **No `.lean` was compiled/imported/modified; no `.olean` was read.** Lean files
  are opened as **text to parse only**.
* **The two enumerators share no code**, but they do share the *reading* of the
  source in §1.1: route B's criterion (★) is derived *from* `MatchAt`, which is
  the point of the exercise, and the derivation is written out in §1.2 so it can
  be audited independently of both.
* **`176` is a statement about the transport `(r,r,r,r)`**, not about the ant:
  `a296_toBlock` replicates one row four times, and that modelling choice (§1.1)
  is where the whole `cutFree` column comes from. See §9.
* **Family 19 is not proved** and enters no family ledger. The 88-clause table is
  a mechanical `q = 7 → q = 9` extrapolation of `pred90`; this lane measures the
  table, it does not license it. `CaseI101`'s own header says the same.
* **The windows of the two forcing classes are INPUT** to §5, not derived. What
  §5 derives is the `t`-threshold, the witness, and the successor. In particular
  band 2's `o ≤ m86 t − 1` endpoint remains an extrapolation (round 36's
  measure), and the `NEG` control shows it is load-bearing: widening it to
  `o ≤ m+1` gives `t = 4` inhabitants.
* **UNVERIFIED here:** every `n ∉ {5,8}`; `L > 14` for `n = 5` and `L > 12` for
  `n = 8`; `t > 200`; every `band ∉ {0,1,2,3}`; every family other than 17 and
  19.

---

## 7. Reproducibility

```
<command>: python3 scripts/fam_census_round37.py --all        <rc>: 0
<command>: python3 scripts/fam_census_round37.py --all        <rc>: 0
<md5>: 714c7f60f78f5968d3451cdfac2eb6a5   150 lines   (both runs)
<command>: cmp run1 run2                                      <rc>: 0  -> byte-identical

<command>: python3 scripts/fam_census_round37.py --selftest   <rc>: 0
<command>: python3 scripts/fam_census_round37.py --selftest   <rc>: 0
<md5>: 2a760f0a59a840b42d0eb1a1fe20aa4a     4 lines   (both runs)
<command>: cmp run1 run2                                      <rc>: 0  -> byte-identical

<command>: python3 scripts/fam_census_round37.py --quiet      <rc>: 0
<command>: python3 scripts/fam_census_round37.py              <rc>: 0
```

```
fec90a4129e6aed05b2d9f7f15175236  scripts/fam_census_round37.py
```

Determinism: no clock, no randomness, no `hash()`-dependent ordering, no set
iteration in any printed order, no environment reads; all printed orders are
list or `sorted()` orders. `--all` exit code is `0` only when **every** axis is
`MATCH` **and** all assertions pass; a failed assertion or an axis `MISMATCH`
prints a banner and exits `1`; a bad command line exits `2`.

Inputs are hashed (md5 = change detector, not authenticity):

```
LangtonsAnt.lean                                d8967292029e5c72a93a0792b445823c   288
persist-d/Structural34Q1.lean                   1d63e1b421379f4fb9b1785ad477a62d  1015
persist-a-width/A219Parity.lean                 f8b1045d9ad2c7a5ec6e7f2f859f7497   608
persist-a-width/A234AllEightN8Survivors.lean    c8732535e4455871739ba6e122177b49   620
persist-a-width/A243ArbitraryEvenTowerFamilies  4f573fe8bbcde9314f71e78791fa0b6e   567
persist-a-width/A295CutFreenessWidthStructure   021b511a6a990051ff0bd933812ce92f   340
persist-a-width/A296CutFreeSurvivorType.lean    356e00e71652c7ccdeda48055456dcdb   272
persist-d/CaseI86SeventeenthFamilyPrefix.lean   59fb402736f021d9a3833da35d51d264   863
persist-d/CaseI93SecondFamilyWitness.lean       a0959dd611eaca3aaa8032b4d6faf615   170
persist-d/CaseI94ThirdFamilyWitness.lean        a8d864d9332d27d34acbaf7be469bb85   171
persist-d/CaseI99Family19Q9ClauseTable.lean     6781571f0ba747fb137b81aaac4d7916   912
persist-d/CaseI101Family19Band23KernelSweep     85e7a0fa7c53ce0dec85878f319c2d51   440
```

(`CaseI99`'s md5 is identical to the round-35/36 archive record, and `A219`'s,
`A296`'s, `A243`'s match round 36's note — the files this lane read have not
moved since those rounds.) A changed input md5 means every number here must be
re-measured.

---

## 8. Self-test inventory — `SELFTEST_PASS=59/59` (34 POS, 25 NEG)

**Positive (34).** cutFree: `n=5,L=12 = 2752`; `n=8,L=8 = 172`; both tables agree
per `(n,L)`; per-word agreement `8191/8191` at both `n`; `172·2^(L−8)` for
`L = 8..14`; the head closed forms `2^L` / `12·2^(L−4)`; exclusive counts
`1024/320/176`; the binomial closed form reproduces matched `1024/576/400` and
exclusive `1024/320/176`; unions `1344` and `1520`; `176 = 2752−2576`; width-6
alone `0/0/0` at `L = 9/10/11`; `n=8 ≡ n=5` for `L ≤ 11`.
Family 19: partition `20/40/24/4` with sum `88`; list-body measurement equals
record measurement; `CaseI101` band lists `24+4` and its two `28` numerals; empty
at `t=4` is exactly `{clauseW_b2, clauseN_b3_B}` in bands 2 and 3; **nothing**
empty at `t=5`; all 28 archived `t=5` and all 26 archived `t=4` witnesses hold
here; the minimal witness equals the archived numeral in all 54; the 28 bodies
are verbatim; the emptiness scan is complete for `t = 3..6`.
CaseI witnesses: family-17 atoms `44/39/2/124`; card `(4)=0,(5)=1` for both
classes; inversion → `79` and `123`; bisected band `2` and `3`; successors
`(79,west)` and `(118,north)`; the same machinery gives `99` and `153` on
family 19; archived `h1/h2/h3` match token for token; bisected band agrees with
`k86` everywhere.

**Negative (25), the ones that keep the positives honest.**

1. `|cutFree 8 12| ≠ 4096` — the criterion is not a relabelled `2^L`.
2. `|cutFree 8 12| ≠ 172·2^4` — the closed form breaks at `n = 8`.
3. `2·96 ≠ 172` — the doubling break at `L = 7→8` is real.
4. exclusive `k=6` is `176 ≠ 0` at `L = 12` (and `0` at `L ≤ 11`).
5. odd widths `1/3/5/7` match `0` words at `L = 12`.
6. `clauseW_b2` has **no** witness at `t = 4` anywhere in its band.
7. `clauseN_b3_B` has **no** witness at `t = 4` anywhere in its band.
8. the same band-3 window with target `0` **is** inhabited at `t = 4` — the
   parity atom is load-bearing.
9. widening band 2 to `o ≤ m+1` **is** inhabited at `t = 4` — the `−1`
   endpoint is load-bearing (and is the extrapolation).
10. `m99 3 = m99 4 = 0`, `m99 5 = 2`, so `m ≥ 2 ⟺ t ≥ 5`.
11. the wrong turn at `(79,west,false)` gives `40`, not `118`.
12. the wrong turn at `(123,north,true)` gives `167`, not `79`.
13. band 2's card(4) = 0 is an **empty interval**; band 3's is a **parity-failing
    singleton** — the two causes are structurally different.
14. both classes are empty at `t = 3` too, so `min_t ≠ 3`.
15. `b86 5 = 39 ≠ 49 = b99 5`, so the family-19 witnesses are `99/153`, not
    `79/123` — the inversion is family-sensitive.
16–20. the reader **rejects** `1 +`, `(1`, `1 + + 2`, `* 3`, `""`.
21. Euclidean `Int`: `(−3)/2 = −2`, `(−3)%2 = 1` (not truncation, `≠ −1`).
22. `clauseN_b3_B`'s `t=4` emptiness is not a scan artefact: its band starts at
    `117 ≤ cap99 4 + 3`.
23. no clause's minimal witness exceeds `cap99(t)` — the scan slack is unused.
24. the brief's `band23 = 48` is **not** bands 2+3 (`28`); `48` is non-band-1.
25. the horizon labels are real: `n ≤ 8`, `L ≤ 14`, `t ≤ 200`, bands `0..3`.

---

## 9. The one number I most distrust

**`CUTFREE8_L0..12 = …, 2576` as a statement about *Langton's Ant*.**

Inside the model it is as solid as this lane can make it: two disjoint
enumerators agree per word (`8191/8191`), the `176` gap is reproduced by a
binomial closed form with no enumeration in it, and the whole `L = 12` row is
`1024 / 576 / 400` matched and `1024 / 320 / 176` exclusive — all four-figure
arithmetic that can be checked by hand on a sheet of paper. What I distrust is
not the arithmetic but the *transport*: `a296_toBlock` maps a word `c₀c₁…` to
the block `(r,r,r,r)` with **four identical rows**. That identity is what makes
`MatchAt` collapse to `2e = 2o = k` and what makes the count `2·(…)`-structured.
Nothing in this lane, and nothing in round 36, derives `(r,r,r,r)` from an
actual ant trajectory. If the realisable row blocks are not of that uniform
shape, `2576` (and `2752` with it) is a count of the wrong object — and the
`176` "deficit" would move with it. Second in line: `EMPTY_AT_T5 = 0`, because
it is the one claim whose truth I only got by upgrading a scan to an a-priori
bound (§4.2) — which I did, but it is a bound read off the *extrapolated* clause
windows, so it inherits their status.
