FILE=scripts/fam_census_round35.py LANE=F9 md5=7afc867b1dbe452f173cf2fdf26ef194 lines=2135
C_LT_2_REFUTED=yes (L=1 head kill for EVERY a<2b; L>=8 tail kill too)
CUT_FREE_8BIT_WINDOW=minimal, smallest counterexample pair (11100000, 11100001)
SELFTEST_PASS=72/72  GATE_RC=0  RUNS_BYTE_IDENTICAL=yes (cmp clean, md5 fdcb43ade8449dd375c610628f920e18)
FAM19_TMIN=5 (EXTRAPOLATION) FAM19_TMIN_published=3 (MEASUREMENT) PRED98_CLAUSE_COUNT=12

# Round 35 / lane F9 — the A306 arithmetic core rechecked, a fourth `cutFree` route, and a control that has teeth

**TIER: EVIDENCE — external exact computation, not a theorem.**
Nothing below is a Lean theorem, nothing entered the trust base, and **no
`.lean` file was written, compiled, modified or invoked** by this lane: no
`lake build`, no `#print axioms`, no `.olean` read, no `SingleBlackEarly` /
`SingleBlackFull` touched. This lane owns exactly three files:

* `scripts/fam_census_round35.py`
* `research/F9_ROUND35.md` (this note)
* `research/gate-logs-2026-12-10-round35/fam_census_round35.all.{log,summary.md}`

`gate_round34.py` and `fam_census_round34.py` were **not** modified (the latter
is hashed as a change detector and never imported). Intermediate artefacts went
to `/tmp`.

Run it:

```
cd /root/langtonsant
python3 scripts/fam_census_round35.py --all        # full report + self-tests
python3 scripts/fam_census_round35.py --selftest   # summary only
```

Observed gate result:

```
assertions: 72 PASS / 72 total  (positive 57/57, negative controls 15/15)
SELFTEST_PASS=72/72
C_LT_2_REFUTED=yes
AXIS A306CORE: MATCH
AXIS CUTFREE4: MATCH
AXIS LIVENESS: MATCH
AXIS P7: MATCH
TIER: EVIDENCE.  Nothing here enters the Lean trust base.
```

`SELFTEST_PASS=<passed>/<total>` with denominator **P+N = 72** (57 positive,
15 negative), not `pos_pass`.

Two consecutive `--all` runs are **byte-identical**:

```
<command>: python3 scripts/fam_census_round35.py --all      <rc>: 0
<command>: python3 scripts/fam_census_round35.py --all      <rc>: 0
<md5>: fdcb43ade8449dd375c610628f920e18   313 lines   (both runs)
<command>: cmp run1 run2                                    <rc>: 0  -> byte-identical
```

The `<command>` / `<md5>` pairing is the reproducibility claim; a bare md5 is
not.

---

## 0. Answers in one screen

| # | question | measured answer | status |
| :-- | :--- | :--- | :--- |
| 1 | `C_LT_2_REFUTED`? (is `∃ a b, b>0, a<2b, ∀ n L, \|cutFree n L\|·b^L ≤ a^L` false at `n = 5`?) | **YES, refuted** — and refutable *at `L = 1`* for **every** admitted `(a,b)`, independently of any census | EXACT ARITHMETIC |
| 1 | first break `L` for `a/b ∈ (0,2)`, `b ≤ 12`, window `L ∈ [8,40]` | **91 pairs, all break inside the window**; 89 break at `L = 8`, only `21/11` (`L = 9`) and `23/12` (`L = 10`) survive to `L = 8` | MEASUREMENT |
| 1 | same, over the full horizon `L ≥ 0` | **every pair breaks at `L = 1`** (91/91) | EXACT ARITHMETIC |
| 1 | `C = 2` (`a = 2b`, the excluded boundary) | **never breaks**: `max_L (\|cutFree 5 L\|·b^L − (2b)^L) = 0` exactly, attained on `L ∈ {0,1,2,3}`; **never positive** | MEASUREMENT |
| 1 | ratios `a/b ≥ 2` | **46 pairs, none breaks** on `L ∈ [0,40]` — the boundary really is `C = 2` | MEASUREMENT |
| 2 | `\|cutFree 5 L\|`, `L = 4..20`, fourth route (automaton DP over the 8-bit class) | `12, 24, 48, 96, 172, 344, 688, 1376, 2752, 5504, 11008, 22016, 44032, 88064, 176128, 352256, 704512` — **17/17 MATCH** | MATCH |
| 2 | `L ≥ 8` doubling `count(L+1)/count(L)` | **exactly 2** on all 12 adjacent pairs; the unique non-doubling step is `L = 7` | MATCH |
| 2 | is the 8-bit window minimal? | **yes** (numerically): 7-bit prefixes leave **20 mixed classes at every `L = 8..14`**; smallest witness pair `11100000` (cut-free) vs `11100001` (cut at width 4) | EVIDENCE |
| 3 | ledger A (word census `L = 12`, 4096 words) | **5** controls with `0 < hits < total` **and** `0 < captured < total` | LIVE |
| 3 | ledger B (family-19 band-1, `t ∈ [4,200]`, 1,605,944 tests) | `inc_plus_one` **394**, `mag_b_1` **802,184**, `band_shift1` **394**, `band12` **762,784** | LIVE |
| 3 | dead/saturated controls (kept, printed) | `reverse_turn` **0** DEAD · `n6_gate` **0 captured** DEAD · `inc_zero` **saturated** · `all_words` **saturated** · `complement_gate` **all verdicts flip** | disclosed |
| + | P7: `pred98_clause_count` | **12** (3+3+3+3) | MEASUREMENT (counting, not completeness) |
| + | P7: `FAM19_TMIN` (12 published band-1 clauses) | **3** — no clause is ever empty on `t ∈ [3,200]` | MEASUREMENT |
| + | P7: `FAM19_TMIN` (full q=9 table) | **5** | **EXTRAPOLATION** |

---

## 1. Axis 1 — the arithmetic core of the A306 refutation

### 1.1 What is being refuted, verbatim

`scratch-codex/persist-a-width/A296CutFreeSurvivorType.lean:247`:

```
def a296_cutFreeCountingObligation : Prop :=
  ∃ (a b : Nat), b > 0 ∧ a < 2 * b ∧
    ∀ (n L : Nat), (a296_cutFreeList n L).length * b ^ L ≤ a ^ L
```

(the rational-rate form of `C < 2`).  The file's own comment already predicts
the answer — "the measured counts have density `43/64`, so the rate is exactly
2 and a `C < 2` law needs a different transport" — and this lane rechecked that
prediction **with exact integers, from scratch**, without importing anyone's
census code.

### 1.2 The two independent exact refutations

`|cutFree 5 L|` was recomputed for `L = 0..40` three ways (see §2).  What it is:

```
L      : 0  1  2  3   4   5   6   7    8    9   10    11    12
count  : 1  2  4  8  12  24  48  96  172  344  688  1376  2752
count/2^L: 1  1  1  1  3/4 3/4 3/4 3/4 43/64 43/64 43/64 43/64 43/64
```

**(i) The head kills the obligation at `L = 1`.**  `|cutFree 5 1| = 2` (a
length-1 word cannot carry a width-2 prefix at all), so the obligation at
`L = 1` reads `2·b ≤ a`, i.e. `a ≥ 2b` — the exact negation of the hypothesis
`a < 2b`.  This is not a census result and needs no enumeration: **for every
`a < 2b` the obligation is false, and `L = 1` is the earliest witness.**  The
measured `first_break` over `L ≥ 0` is therefore `1` for all 91 pairs, which the
log prints as `(1)` in every cell.

**(ii) The tail kills it a second time, independently of the head.**  For
`L ≥ 8`, `|cutFree 5 L|·b^L / a^L = (43/64)·(2b/a)^L`, which is unbounded
whenever `a < 2b`.  So even if the `L ≤ 3` regime were excused (say by a
restricted obligation `L ≥ 8`), no `C < 2` survives.  The measured window
`L ∈ [8,40]` shows all 91 admitted pairs breaking; the two that survive `L = 8`
are exactly the ratios above `172^(1/8) = 1.8957…`, namely `21/11` and `23/12`.

### 1.3 The commissioned per-pair table

91 reduced `a/b ∈ (0,2)` with `b ≤ 12`.  The log prints, for each pair,
`a : first_break_L in [8,40] (sign of `|cutFree 5 L|·b^L − a^L` at `L = 8`)`
followed by `(first_break_L over all L ≥ 0)`.  Summary:

* 89 pairs have a **positive** difference already at `L = 8` → `first_break = 8`;
* `21/11` breaks at `L = 9`, `23/12` at `L = 10` — they are the only negative
  cells at `L = 8`;
* **no** pair fails to break inside `[8,40]`; **no** pair fails to break over
  `L ≥ 0`.

### 1.4 The `C = 2` boundary — measured, not assumed

For `a = 2b` the difference is `b^L·(|cutFree 5 L| − 2^L)`.  Measured for every
`b ≤ 12` over `L = 0..40`: the **maximum is exactly `0`**, attained on
`L ∈ {0,1,2,3}` — precisely where `|cutFree 5 L| = 2^L`.  It is **never
positive**.  So `C = 2` genuinely does not break, and the failure for `a < 2b`
is not an off-by-one artefact: the only non-strict regime is `L ≤ 3`, and
`a < 2b` excludes exactly that.  Conversely, 46 sampled pairs with `a/b ≥ 2`
never break on `L ∈ [0,40]`: the threshold is exactly `2`.

### 1.5 The honest caveat about the window

The commissioned window alone is **not** a complete refutation: for
`(2b−1)/b` the first `b` whose break falls **outside** `[8,40]` is `b = 51`
(`101/51` breaks only later).  Every `b ≤ 50` does break inside the window.
This is exactly why §1.2(i) matters: the `L = 1` argument is *complete*, the
window table is *evidence inside a horizon*.

### 1.6 Supplementary (not commissioned): the same refutation for other `n`

| `n` | `\|cutFree n 12\|` | `\|cutFree n 13\|` | `\|cutFree n 14\|` | density at `L = 12` |
| :-- | ---: | ---: | ---: | ---: |
| 2 | 4096 | 8192 | 16384 | 1 |
| 3 | 3072 | 6144 | 12288 | 3/4 |
| 4 | 3072 | 6144 | 12288 | 3/4 |
| 5 | 2752 | 5504 | 11008 | 43/64 |
| 6 | 2752 | 5504 | 11008 | 43/64 |
| 7 | 2576 | 5152 | 10304 | 161/256 |
| 8 | 2576 | 5152 | 10304 | 161/256 |

The density is strictly positive for every `n`, so the `C < 2` obligation is
false for `n = 2..8` by the same tail argument.  `n = 5` and `n = 6` agree
**everywhere** for a structural reason that is *measured* here: odd widths `1`,
`3`, `5` match **0** of the 4096 words at `L = 12`, so the extra width-5 arm of
`n = 6` can never fire.

**UNVERIFIED beyond `L = 40`.**

---

## 2. Axis 2 — a *fourth* independent route to the `cutFree` closed form

### 2.1 Four routes, three of them disjoint from anything in rounds 31–34

| route | implementation | agreement |
| :-- | :--- | :--- |
| **r1** | literal `Block = Row×Row×Row×Row` values, the full `A219.MatchAt` with **four separately evaluated equations** and all four rows kept distinct | `= r2` on `L = 4..14` |
| **r2** | bit-mask enumeration of all `2^L` words (own interleave) | `= r3` on `L = 0..18` |
| **r2b** | the **A304b** local two-pattern form (`k=2` on bits `0..3`: `b0≠b2 ∧ b1≠b3`; `k=4` on bits `0..7`: `cnt[b0,b2,b4,b6]=2 ∧ cnt[b1,b3,b5,b7]=2`) — a cross-check only | `= r2` on `L = 4..16` |
| **r3** | **integer automaton DP** whose state is the equivalence class of the first 8 bits, `(ev[:4], od[:4])` | the route that produces the table |

r3 is the commissioned fourth path: A304b's automaton is a `List`-based `foldl`
over a bounded prefix, round 34's third path was the A298 four-field criterion
by brute force — **neither is used here**.  r3 is an integer DP over 256
states; it reaches all `2^8 = 256` classes at `L = 8` and still has exactly 256
at `L = 20`.

### 2.2 The table, `L = 4..20`

```
L  :  4   5   6   7    8    9   10    11    12    13     14     15
     12  24  48  96  172  344  688  1376  2752  5504  11008  22016
L  : 16     17      18      19      20
     44032  88064   176128  352256  704512
```

**17/17 MATCH** against `12, 24, 48, 96, 172, 344, 688, …` extended by the two
published closed forms (`3·2^L/4` on `4 ≤ L ≤ 7`, `43·2^(L−6) = 172·2^(L−8)`
on `L ≥ 8`).  The doubling ratio is exactly 2 on every adjacent pair from
`L = 8`; the unique non-doubling step is `L = 7` (`2·96 = 192 ≠ 172`).

### 2.3 Minimality of the 8-bit window — numerical evidence

Grouping the `2^L` words by their first `p` bits and asking whether a group
contains **both** verdicts:

| `L` | mixed 7-bit classes | mixed 6-bit classes |
| ---: | ---: | ---: |
| 8..14 | **20** (each) | **20** (each) |

So 7 bits are **not** enough at any `L ∈ [8,14]`, and 8 bits are enough
(r3 = r2 on every `L ≤ 18`; the state space is exactly 256).  The smallest
counterexample pair (`L = 8`, bit strings in the order `c0 c1 … c7`):

```
c0..c7 = 1 1 1 0 0 0 0 0   -> cutFree = True
c0..c7 = 1 1 1 0 0 0 0 1   -> cutFree = False
```

They agree on the first 7 bits and differ only in bit 7, i.e. `od[3]`, the last
input of the width-4 condition `cnt([b1,b3,b5,b7]) = 2`.  The same pair is mixed
at every `L = 8..14`, so the witness is not an artefact of `L = 8`.

**UNVERIFIED beyond `L = 20`** (the DP would stay exact — it is a finite
automaton — but its abstraction is brute-force tested only to `L = 18`).

---

## 3. Axis 3 — liveness controls with teeth

The round-33/34 lesson is that `reverse_turn` is **dead by construction**
(`turn(c,·)` is a bijection of the four headings for each colour, so reversing
it only permutes the eight `(colour, heading)` pairs and the increment multiset
`{+a,+a,+b,+b,−a,−a,−b,−b}` is invariant).  It is kept in the ledger and
labelled **DEAD**, never counted as a pass.

### 3.1 Ledger A — the *word census* (`L = 12`, 4096 words, baseline 2752)

Each control **changes the counted object** (not a label, not a permutation):

| control | hits | captured | label | what is counted |
| :--- | ---: | ---: | :--- | :--- |
| `complement_gate` | 1344 | 4096 | **SATURATED** (all verdicts flip) | words that *do* carry a width-2/4 match |
| `k2_only` | 3072 | 320 | LIVE | width-2-free words (width-4 arm deleted) |
| `k4_only` | 3520 | 768 | LIVE | width-4-free words (width-2 arm deleted) |
| `k1to8` | 2576 | 176 | LIVE | free of every width `1..8` (width-6 arm fires) |
| `k6_only` | 3696 | 1296 | LIVE | width-6-free words (an arm `n=5` does not contain) |
| `reversed_word` | 2752 | 1784 | LIVE | the **reversal image** `{w : rev(w) cut-free}` |
| `n6_gate` | 2752 | **0** | **DEAD** | cut-free below 6 — the extra arm is width 5, and odd widths match nothing |

Two subtleties worth stating:

* `reversed_word` has the **same total** as the baseline (2752) because
  reversal is a bijection, yet it captures **1784** verdict differences.  A
  control can be live at the verdict level while the count is invariant.
* `n6_gate` is dead for a **measured structural** reason (odd widths `1, 3, 5`
  match 0 words at `L = 12`), not because of a relabelling — the opposite
  failure mode to `reverse_turn`, and it is labelled DEAD all the same.

### 3.2 Ledger B — the family-19 band-1 trajectory census (`t ∈ [4,200]`)

1,605,944 tests (`10t−1` levels × 8 `(colour, heading)` pairs per `t`), baseline
**0** hits — the measured q=9 no-self-loop law.

| control | hits | captured | label |
| :--- | ---: | ---: | :--- |
| `inc_plus_one` | 394 | 394 | LIVE (2 per horizon: the `−b` arm lands on the band-1 lower edge) |
| `mag_b_1` | 802184 | 802184 | LIVE |
| `band_shift1` | 394 | 394 | LIVE |
| `band12` | 762784 | 762784 | LIVE |
| `reverse_turn` | **0** | **0** | **DEAD** (permutation — cannot move the count) |
| `inc_zero` | 1605944 | 1605944 | **SATURATED** (all-or-nothing) |

The six family-19 numbers reproduce round 34's values exactly
(`0 / 1605944 / 394 / 802184 / 394 / 762784`) from an independently written
implementation.  Requirement satisfied: **≥ 2** controls (here 5 and 4
respectively) with `0 < captured < total`, and every dead or saturated control
is printed and labelled.

**UNVERIFIED beyond `t = 200`.**

---

## 4. P7 recomputation — family-19 `q = 9`, MEASUREMENT vs EXTRAPOLATION

Read from `scratch-codex/persist-d/CaseI98Family19ClauseTable.lean` and
re-evaluated (a mini expression reader parses `a98/b98/m98/k98` and the twelve
clause bodies; `cap98` is attested but deliberately not evaluated because its
body applies the function `m98`).

| quantity | value | label |
| :--- | :--- | :--- |
| `pred98_clause_count` | **12** (`3+3+3+3`) | **MEASUREMENT** — *counting, not completeness* |
| `FAM19_TMIN` (12 published band-1 clauses) | **3** | **MEASUREMENT** |
| `FAM19_TMIN` (full q = 9 table) | **5** | **EXTRAPOLATION** |

Why the split is a measurement and not an assertion:

* every clause body is **verbatim** the template
  `k98 t L = 1 ∧ j·t ≤ o ∧ o ≤ m98 t + 1 + j·t` with `o = L − (10t−1)`
  (note `r1` writes bare `t`, `r2/r3/r4` write `j * t` — the attestation keeps
  the source spelling);
* a **full scan** of the band-1 slice at every `t ∈ [3,200]` finds **no empty
  clause**: the published prefix imposes no `t`-minimum of its own, hence `3`
  (the standing `t ≥ 3` horizon) is a MEASUREMENT, not a kill;
* `m98 3 = 0`, `m98 4 = 0`, `m98 5 = 2`.  A **full-table** clause of the shape
  `o ≤ m98 t + c` with `c ≤ −1` is empty exactly when `m98 t = 0`, i.e. at
  `t = 3` and `t = 4`, forcing `t ≥ 5`.  **No such clause exists in the file**
  (all twelve carry the guard `k98 t L = 1`), so `5` is inherited *by shape*
  from families 17/18 — an EXTRAPOLATION;
* the looser shape `o ≤ m98 t` (`c = 0`) is first non-empty at `t = 3` and
  degenerates to the single offset `o = 0` at `t = 4` — non-empty.  That single
  offset is the whole difference between the two readings.

The `t = 4` witnesses recomputed here are exactly P7's published table:
`43, 47, 51, 55` (`j = 1..4`), with `o = 4j` and `L = 39 + 4j`.

**UNVERIFIED beyond `t = 200`, and for every band other than band 1** (the file
contains no such clause, so their emptiness is not measured at all).

### 4.5 Cross-lane notes (read-only, **not** compiled by this lane)

Two other lanes landed files in the same round while this census was running.
This lane read them at the end -- read-only, no compile, no import -- and records
what agrees and where the scope limit is.  **Neither file is hashed in the gate
log**, precisely because they are other lanes' live deliverables.

* `artifact/frontiers-2026-12-10/persist-a-width/A306RefuteCutFreeCountingObligation.lean`
  (lane P1, dropped 14:12 today) proves `not a296_cutFreeCountingObligation` by
  the **`L >= 8` tail**, with the explicit witness `L = max 8 (2*b)` and a
  binomial step `43*c^L > 64*d^L >= 64*a^L` (`c = 2b`, `d = 2b-1`), plus
  `a306_sharp_threshold` for `a = 2b`.  Both halves are exactly what this lane
  **measured** independently and before reading that file: the `C = 2` maximum
  difference is exactly `0` and never positive for every `b <= 12`, and every
  admitted pair breaks inside `[8,40]` -- the first exception is `b = 51`, i.e.
  exactly the regime where the witness `L = max 8 (2b)` must exceed 40 (my
  edge-family table).  Nothing in A306 was compiled, imported or checked here;
  only its statement was read.  **One thing A306 does not use and this lane did
  measure:** the obligation is already false at `L = 1` for every `a < 2b`,
  because `|cutFree 5 1| = 2`.  That refutation costs no closed form at all.

* `scratch-codex/persist-d/CaseI99Family19Q9ClauseTable.lean` (lane P5, 14:07)
  now offers a **candidate** full `q = 9` table (88 clauses, bands 0..3) by
  *mechanical extrapolation* of the family-17 table, labelled
  `COUNTING, NOT COMPLETENESS` and **not** BFS-cross-checked; it kernel-checks
  that its minimal `t` over `t >= 4` is exactly **5**.  This *corroborates* the
  `FAM19_TMIN (full) = 5` label and does **not** convert it into a measurement:
  the table is one lane's extrapolation, so the agreement is between two
  extrapolations with disjoint code, not evidence about the true reachable set.
  This lane's P7 verdict stays scoped to `CaseI98Family19ClauseTable.lean` --
  the twelve coarse band-1 clauses P7 published -- whose band-1 slice I did scan
  in full.  Worth recording: CaseI99's `t = 4` casualties have the shapes
  `0 <= o <= m - 1` and a band-3 parity clause, i.e. exactly the
  `o <= m98 t + c` with `c = -1` mechanism this lane identified from
  `m98 4 = 0`.

---

## 5. What this does **NOT** claim

* **Not a theorem.** `|cutFree 5 L|` is an external recomputation of a Lean
  `def`'s value; it does not enter the trust base and says nothing about the
  kernel.
* **`C < 2` is refuted, not proved.** `C_LT_2_REFUTED=yes`.  The A306 lane may
  read this as: the obligation as *stated* (`∃ a b, a < 2b`) is false at
  `n = 5`, and it is false for a *trivial* reason at `L = 1` that no census can
  repair — a repaired obligation needs either a restricted `L` window (and then
  the `L ≥ 8` tail kills it) or a different transport (as A296 itself says).
* **The 8-bit window is measured minimal, not proved minimal.** The evidence is
  a counterexample pair per `L ∈ [8,14]`; the *proof* must come from a Lean lane.
* **`FAM19_TMIN = 5` remains an EXTRAPOLATION.**  It is a property of the
  *full* multi-band table.  As of this round a **candidate** full table exists
  (CaseI99, mechanical extrapolation, not BFS-checked) and it agrees, but two
  extrapolations agreeing is not a measurement.  Family 19 stays **NOT proved**;
  CaseI98's twelve published clauses are coarse band-1 only.
* No claim about `L > 40`, `t > 200`, `b > 60`, or any band ≠ 1.
* No `.lean` file was read for verification of *my* output and none was
  produced: this lane is Python only, by design.

---

## 6. Full stdout of the gate

Verbatim `python3 scripts/fam_census_round35.py --all` (RC 0), 313 lines, md5
`fdcb43ade8449dd375c610628f920e18`:

```
ROUND 35 / LANE F9 -- exact-arithmetic census.
TIER: EVIDENCE -- external exact computation, not a theorem.
No `.lean` compiled / imported / modified, no `.olean` read, nothing
enters the Lean trust base.

== 0. sources read (md5 = change detector, not authenticity) ==
  LangtonsAnt.lean                                               md5 d8967292029e5c72a93a0792b445823c lines   288
  scratch-codex/persist-a-width/A219Parity.lean                  md5 f8b1045d9ad2c7a5ec6e7f2f859f7497 lines   608
  scratch-codex/persist-a-width/A232AllEightCutFreeWitnesses.lean md5 cee0fa855aca4f1ca92c676ab83a0635 lines   914
  scratch-codex/persist-a-width/A243ArbitraryEvenTowerFamilies.lean md5 4f573fe8bbcde9314f71e78791fa0b6e lines   567
  scratch-codex/persist-a-width/A296CutFreeSurvivorType.lean     md5 356e00e71652c7ccdeda48055456dcdb lines   272
  scratch-codex/persist-a-width/A298CutFreeMatchCriterion.lean   md5 eb7b078561080372fae8ae7b02aa8613 lines   331
  scratch-codex/persist-a-width/A304CutFreeClosedFormEight.lean  md5 a3c91201954d524d31eb50b8bbd9eb1b lines   442
  scratch-codex/persist-a-width/A304bCutFreeTransferMatrix.lean  md5 a76ac017ae8d960e39bada7e095768aa lines   980
  scratch-codex/persist-a-width/A305CutFreeEqualityRegion.lean   md5 f95bfbb4179971fd35f984aaded41b60 lines   844
  scratch-codex/persist-d/CaseI98Family19ClauseTable.lean        md5 4b604cbc940c4e4423895c7d718eba2b lines   356
  scratch-codex/persist-d/Structural34Q1.lean                    md5 1d63e1b421379f4fb9b1785ad477a62d lines  1015
  scripts/fam_census_round34.py                                  md5 c4a84b3bd6d3aee5d74d23fedcc582b0 lines  1661

== 1. definitions re-read from source (attested verbatim) ==
  LangtonsAnt.turn          line  37 : if black then d.left else d.right
  Direction.right                : {'north': 'east', 'east': 'south', 'south': 'west', 'west': 'north'}
  Direction.left                 : {'north': 'west', 'east': 'north', 'south': 'east', 'west': 'south'}
  turn table (colour, heading)   : {(0, 'north'): 'east', (0, 'east'): 'south', (0, 'south'): 'west', (0, 'west'): 'north', (1, 'north'): 'west', (1, 'east'): 'north', (1, 'south'): 'east', (1, 'west'): 'south'}
  Structural34Q1.lamPQ           : lamPQ 7 13 = {'north': 13, 'east': 7, 'south': -13, 'west': -7}
  lamPQ probe (43,39)/(43,40)    : {'north': 39, 'east': 43, 'south': -39, 'west': -43} / {'north': 40, 'east': 43, 'south': -40, 'west': -43}
  A219Parity.lean:Width      line  226 : (r.ev.length : Int) = M ∧ (r.od.length : Int) = M
  A219Parity.lean:MatchAt    line  259 : Width M B0 ∧ Width M B1 ∧ Width M B2 ∧ Width M B3 ∧ B0.ones = M + B3.sgn ∧ B1.ones = M + B2.sgn ∧ B2.ones = M - B0.sgn ∧ B3.ones = M - B1.sgn
  A232AllEightCutFreeWitnesses.lean:pref line  102 : ⟨r.ev.take k, r.od.take k⟩
  A232AllEightCutFreeWitnesses.lean:CutFree line  118 : ∀ k : Nat, 1 ≤ k → k < 5 → ¬ MatchAt (k : Int) (pref B.1 k) (pref B.2.1 k) (pref B.2.2.1 k) (pref B.2.2.2 k)
  A243ArbitraryEvenTowerFamilies.lean:prefBlock line  133 : (A234.pref B.1 k, A234.pref B.2.1 k, A234.pref B.2.2.1 k, A234.pref B.2.2.2 k)
  A296CutFreeSurvivorType.lean:a296_evOd line  111 : a296_evOd rest; (b0 :: ev, b1 :: od)
  A296CutFreeSurvivorType.lean:a296_toBlock line  117 : let (ev, od) := a296_evOd (Vector.toList w) let r : Row := ⟨ev, od⟩ (r, r, r, r)
  A296CutFreeSurvivorType.lean:a296_cutFreeBelowDec line  130 : (List.range n).all (fun k => if 1 ≤ k then !(a296_prefixMatchedDec k w) else true)
  A296CutFreeSurvivorType.lean:a296_cutFreeList line  154 : (a296_allWords L).filter (fun w => a296_cutFreeBelowDec n w)
  A296CutFreeSurvivorType.lean:a296_cutFreeCountingObligation line  247 : ∃ (a b : Nat), b > 0 ∧ a < 2 * b ∧ ∀ (n L : Nat), (a296_cutFreeList n L).length * b ^ L ≤ a ^ L
  the obligation this round refutes, verbatim:
    ∃ (a b : Nat), b > 0 ∧ a < 2 * b ∧ ∀ (n L : Nat), (a296_cutFreeList n L).length * b ^ L ≤ a ^ L

== AXIS 1. A306's arithmetic core: the a296 `C < 2` obligation ==
  `|cutFree 5 L|` recomputed exactly for L = 0..40 by route r3
  (an integer automaton DP over the 8-bit prefix classes), and
  independently by r1/r2 on the ranges they cover (section 2).
    |cutFree 5 L| for L = 0..12 : [1, 2, 4, 8, 12, 24, 48, 96, 172, 344, 688, 1376, 2752]
    density |cutFree 5 L| / 2^L  : ['1', '1', '1', '1', '3/4', '3/4', '3/4', '3/4', '43/64', '43/64', '43/64', '43/64', '43/64']
  the COUNT is exactly 2^L (density 1) for L <= 3 -- no width-2 match exists
  yet: a width-2
  prefix needs 4 bits -- density exactly 3/4 for 4 <= L <= 7, and exactly 43/64
  for every L >= 8.
  (43/64 is why the rate is 2: any positive density at 2^L growth forces a/b >= 2.)

  (1a) EVERY reduced a/b in (0,2) with b <= 12, commissioned window L in [8,40]:
    cell = `a : first_break_L in [8,40] (sign of the difference at L = 8)`
           then `(first_break_L over the full horizon L >= 0)`; all exact integers.
     1  1:8(+) (1)
     2  1:8(+) (1)  3:8(+) (1)
     3  1:8(+) (1)  2:8(+) (1)  4:8(+) (1)  5:8(+) (1)
     4  1:8(+) (1)  3:8(+) (1)  5:8(+) (1)  7:8(+) (1)
     5  1:8(+) (1)  2:8(+) (1)  3:8(+) (1)  4:8(+) (1)  6:8(+) (1)  7:8(+) (1)  8:8(+) (1)  9:8(+) (1)
     6  1:8(+) (1)  5:8(+) (1)  7:8(+) (1)  11:8(+) (1)
     7  1:8(+) (1)  2:8(+) (1)  3:8(+) (1)  4:8(+) (1)  5:8(+) (1)  6:8(+) (1)  8:8(+) (1)  9:8(+) (1)  10:8(+) (1)  11:8(+) (1)  12:8(+) (1)  13:8(+) (1)
     8  1:8(+) (1)  3:8(+) (1)  5:8(+) (1)  7:8(+) (1)  9:8(+) (1)  11:8(+) (1)  13:8(+) (1)  15:8(+) (1)
     9  1:8(+) (1)  2:8(+) (1)  4:8(+) (1)  5:8(+) (1)  7:8(+) (1)  8:8(+) (1)  10:8(+) (1)  11:8(+) (1)  13:8(+) (1)  14:8(+) (1)  16:8(+) (1)  17:8(+) (1)
    10  1:8(+) (1)  3:8(+) (1)  7:8(+) (1)  9:8(+) (1)  11:8(+) (1)  13:8(+) (1)  17:8(+) (1)  19:8(+) (1)
    11  1:8(+) (1)  2:8(+) (1)  3:8(+) (1)  4:8(+) (1)  5:8(+) (1)  6:8(+) (1)  7:8(+) (1)  8:8(+) (1)  9:8(+) (1)  10:8(+) (1)  12:8(+) (1)  13:8(+) (1)  14:8(+) (1)  15:8(+) (1)  16:8(+) (1)  17:8(+) (1)  18:8(+) (1)  19:8(+) (1)  20:8(+) (1)  21:9(-) (1)
    12  1:8(+) (1)  5:8(+) (1)  7:8(+) (1)  11:8(+) (1)  13:8(+) (1)  17:8(+) (1)  19:8(+) (1)  23:10(-) (1)
    pairs checked: 91
    sign at L = 8 is + for 89 pairs, - for 2: the survivors are exactly the ratios
    closest to 2, i.e. a/b > 172^(1/8) = 1.8957.. : [(21, 11), (23, 12)]
    pairs with NO break in [8,40]: none
    pairs with NO break over L >= 0: none
    every pair breaks at L = 1 over the full horizon: True

  (1b) WHY L = 1 already settles it (the exact arithmetic, no enumeration needed):
    |cutFree 5 1| = 2, so the obligation at L = 1 reads
    2 * b <= a, i.e. a >= 2b -- which contradicts a < 2b.  So for EVERY
    (a,b) admitted by the obligation the hypothesis is violated at L = 1.
    The L >= 8 tail gives a SECOND, independent refutation:
    |cutFree 5 L| * b^L / a^L = (43/64) * (2b/a)^L, unbounded for every a < 2b.
    Measured: the largest a for each b (a = 2b-1) still breaks in [8,40] for
    every b <= 50; the smallest b with NO break inside the window is b = 51.
    edge family (2b-1)/b, first_break in [8,40] vs over all L:
      b= 1 a=  1 : window 8   all 1
      b= 2 a=  3 : window 8   all 1
      b= 3 a=  5 : window 8   all 1
      b= 4 a=  7 : window 8   all 1
      b= 5 a=  9 : window 8   all 1
      b= 8 a= 15 : window 8   all 1
      b=11 a= 21 : window 9   all 1
      b=12 a= 23 : window 10   all 1
      b=20 a= 39 : window 16   all 1
      b=30 a= 59 : window 24   all 1
      b=40 a= 79 : window 32   all 1
      b=50 a= 99 : window 40   all 1
      b=51 a=101 : window None   all 1
      b=55 a=109 : window None   all 1
      b=60 a=119 : window None   all 1
    (UNVERIFIED beyond b = 60: no claim is made about b > 60.)

  (1c) the C = 2 boundary: is anything <= 0 for a = 2b?  MEASURED:
    b   max_L(|cutFree 5 L|*b^L - a^L)   argmax   zeros
     1                             0   L= 3     [0, 1, 2, 3]
     2                             0   L= 3     [0, 1, 2, 3]
     3                             0   L= 3     [0, 1, 2, 3]
     4                             0   L= 3     [0, 1, 2, 3]
     5                             0   L= 3     [0, 1, 2, 3]
     6                             0   L= 3     [0, 1, 2, 3]
     7                             0   L= 3     [0, 1, 2, 3]
     8                             0   L= 3     [0, 1, 2, 3]
     9                             0   L= 3     [0, 1, 2, 3]
    10                             0   L= 3     [0, 1, 2, 3]
    11                             0   L= 3     [0, 1, 2, 3]
    12                             0   L= 3     [0, 1, 2, 3]
    every max is 0 (i.e. <= 0, no break) : True
    the maximum is attained exactly on L in {0,1,2,3}, where |cutFree 5 L| = 2^L, so
    the difference is b^L * (|cutFree 5 L| - 2^L) = 0.  It is NEVER positive.
    Strictness is therefore on the right side of the boundary and the failure for
    a < 2b is not a rounding artefact: the equality L <= 3 case is the ONLY
    non-strict regime, and it is excluded by a < 2b.

  UNVERIFIED beyond L = 40: this lane makes no measurement there.  (The A304
  closed form is a kernel theorem for every L >= 8, and the DP is an exact
  automaton; but the 8-bit abstraction is brute-force cross-checked only up to
  L = 18, so nothing above L = 40 is claimed here.)

  (1d) ratios at or above 2 (NOT admitted by the obligation) must NOT break:
    pairs checked (a/b >= 2, b <= 12): 46 ; any break: none

  (1e) SUPPLEMENTARY, same refutation for other n (not commissioned; L = 12..14):
    n   |cutFree n 12|  |cutFree n 13|  |cutFree n 14|   density at L=12
     2            4096            8192           16384   1
     3            3072            6144           12288   3/4
     4            3072            6144           12288   3/4
     5            2752            5504           11008   43/64
     6            2752            5504           11008   43/64
     7            2576            5152           10304   161/256
     8            2576            5152           10304   161/256
    n = 5 and n = 6 agree everywhere because a width-5 match is impossible: odd
    widths 1, 3, 5 match this many of the 4096 words at L = 12: {1: 0, 3: 0, 5: 0}
  C_LT_2_REFUTED=yes
  AXIS 1 VERDICT: MATCH

== AXIS 2. a FOURTH route to the cutFree closed form, L = 4..20 ==
  routes:  r1 = literal 4-tuples of rows, full MatchAt (4 separate
                equations, all four rows kept distinct);
           r2 = bit-mask enumeration of all 2^L words;
           r2b = the A304b local two-pattern form (k=2 on bits 0..3,
                k=4 on bits 0..7) -- a cross-check, not the route;
           r3 = integer automaton DP, state = (ev[:4], od[:4]),
                i.e. the equivalence class of the first 8 bits.
  r1 agrees with r2 on L = 4..14 : True
  r2 agrees with r3 on L = 0..18   : True
  r2b agrees with r2 on L = 4..16 : True
    L   r3 count    published    verdict
     4         12           12    MATCH
     5         24           24    MATCH
     6         48           48    MATCH
     7         96           96    MATCH
     8        172          172    MATCH
     9        344          344    MATCH
    10        688          688    MATCH
    11       1376         1376    MATCH
    12       2752         2752    MATCH
    13       5504         5504    MATCH
    14      11008        11008    MATCH
    15      22016        22016    MATCH
    16      44032        44032    MATCH
    17      88064        88064    MATCH
    18     176128       176128    MATCH
    19     352256       352256    MATCH
    20     704512       704512    MATCH
  published forms: 3*2^L/4 on 4 <= L <= 7, 43*2^(L-6) on L >= 8,
  equivalently 172*2^(L-8).  Row-by-row agreement: True
  doubling law ratio count(L+1)/count(L) on L = 8..20 : ['2', '2', '2', '2', '2', '2', '2', '2', '2', '2', '2', '2']
  the non-doubling step below L = 8: L = [7]
  the DP has 256 distinct states at L = 8 and 256 at L = 20 (= 2^8, the whole
  8-bit window is reachable and the state space saturates there).

  MINIMALITY of the 8-bit window (numerical evidence, not a proof):
    L   mixed 7-bit classes   mixed 6-bit classes
     8                     20                     20
     9                     20                     20
    10                     20                     20
    11                     20                     20
    12                     20                     20
    13                     20                     20
    14                     20                     20
    ('mixed' = prefix classes containing BOTH verdicts; a nonzero
     count at every L in 8..14 shows 7 bits are NOT enough.)
    7 bits sufficient anywhere on 8..14 : False
    smallest counterexample pair at L = 8 (bit 0 = c0, first bit first):
      c0..c7 = 11100000  -> cutFree = True
      c0..c7 = 11100001  -> cutFree = False
      they agree on the first 7 bits (key = 7) and differ only in bit 7, the
      8th bit, which is od[3] and is the last input of the width-4
      condition `cnt([b1,b3,b5,b7]) = 2`.  So the window is exactly 8 bits:
      7 bits are insufficient (measured above) and 8 bits suffice
      (r3 == r2 on every L <= 18, and 256 states at L = 8 and 20).
  UNVERIFIED beyond L = 20: not recomputed in this round.  The DP would stay exact
  (it is a finite automaton with 256 states), but the abstraction's
  correctness is only brute-force tested to L = 18.
  AXIS 2 VERDICT: MATCH

== AXIS 3. LIVENESS: controls that change the COUNTED OBJECT ==
  Ledger A -- word census at L = 12, universe = 4096 words.
  baseline count 2752 / 4096.
  control             hits   total  captured  label / what is counted
  baseline            2752    4096         0  BASELINE(reference row; its `captured` is 0 by definition)
  complement_gate     1344    4096      4096  SATURATED(all verdicts flip)
                   -> words that DO carry a width-2 or width-4 match
  k2_only             3072    4096       320  LIVE-PARTIAL(0<hits<total and 0<captured<total)
                   -> width-2-free words (the width-4 arm is deleted, not renamed)
  k4_only             3520    4096       768  LIVE-PARTIAL(0<hits<total and 0<captured<total)
                   -> width-4-free words (the width-2 arm is deleted)
  k1to8               2576    4096       176  LIVE-PARTIAL(0<hits<total and 0<captured<total)
                   -> words free of every width 1..8 match (four new arms, width 6 fires)
  k6_only             3696    4096      1296  LIVE-PARTIAL(0<hits<total and 0<captured<total)
                   -> width-6-free words (an arm the n=5 gate does not contain)
  reversed_word       2752    4096      1784  LIVE-PARTIAL(0<hits<total and 0<captured<total)
                   -> the REVERSAL IMAGE set {w : rev(w) cut-free}
  n6_gate             2752    4096         0  DEAD(0 captured)
                   -> cut-free below 6 (the extra arm is width 5, an odd width)
  all_words           4096    4096      1344  SATURATED(hits=total)
                   -> the whole universe (gate deleted)
  controls with 0 < captured < total : 5  ['k2_only', 'k4_only', 'k1to8', 'k6_only', 'reversed_word']
  DEAD / SATURATED controls (kept, printed, not deleted) : [('complement_gate', 'SATURATED(all verdicts flip)'), ('n6_gate', 'DEAD(0 captured)'), ('all_words', 'SATURATED(hits=total)')]
  note `reversed_word`: its COUNT equals the baseline count (2752) by
    bijectivity of reversal, yet it captures 1784 verdict differences
    -- i.e. a control can be live at the verdict level while the total is invariant.
  note `n6_gate` is DEAD by a MEASURED structural reason, not by a label change:
    the extra arm is width 5 (odd), and odd widths match 0 words.  The same
    reason makes `k1234`-style widening dead; only the width-6 arm in `k1to8`
    fires (400 words at L = 12 have a width-6 match).

  Ledger B -- family-19 band-1 trajectory census, t in [4,200], band-1 slice
  size 10t-1 (measured law holds: True), tests 1605944, baseline hits 0.
  control              hits    total  captured  label
  baseline                0  1605944         0  BASELINE(reference row; 0 hits is the q=9 law, not a control result)
  inc_plus_one          394  1605944       394  LIVE-PARTIAL(0<hits<total and 0<captured<total)
                   -> every increment shifted by +1 (a different step map)
  mag_b_1            802184  1605944    802184  LIVE-PARTIAL(0<hits<total and 0<captured<total)
                   -> step magnitudes replaced by (b, 1) (a different walk)
  band_shift1           394  1605944       394  LIVE-PARTIAL(0<hits<total and 0<captured<total)
                   -> the target set translated by one level (a different target)
  band12             762784  1605944    762784  LIVE-PARTIAL(0<hits<total and 0<captured<total)
                   -> the target widened to bands 1 or 2 (a different target)
  reverse_turn            0  1605944         0  DEAD(0 hits) DEAD(0 captured)
                   -> turn reversed (a PERMUTATION of the eight (colour, heading) pairs)
  inc_zero          1605944  1605944   1605944  SATURATED(hits=total) SATURATED(all verdicts flip)
                   -> increments deleted (successor = L, so every test hits)
  controls with 0 < captured < total : 4  ['inc_plus_one', 'mag_b_1', 'band_shift1', 'band12']

  DEAD-CONTROL LEDGER (the round-33/34 lesson, re-measured):
    reverse_turn : 0 hits of 1605944, captured 0 -- DEAD.
      reason: turn(c,.) is a bijection of the four headings for each
      colour, so reversing it only permutes the eight (colour,heading) pairs.
      The multiset {+a,+a,+b,+b,-a,-a,-b,-b} of increments is invariant, so the
      count CANNOT move.  This is a relabelling, not a control.
    inc_zero     : 1605944 hits of 1605944, captured 1605944 -- SATURATED.
      reason: deleting the increments makes every successor equal to
      L, which is always in its own band; all-or-nothing, so it proves the
      counter runs but cannot grade a near miss.
    all_true (ledger A) : 4096 hits of 4096 -- SATURATED by construction.
    complement_gate (ledger A) : captured 4096 = total 4096 -- SATURATED (it flips
      every verdict, so it is an all-or-nothing control even though its hit
      count 1344 is strictly between 0 and 4096).
  UNVERIFIED beyond t = 200: the trajectory census is not extended
  past t = 200, and nothing here constrains the full q=9 table
  (which is not in any file this lane hashed; see the note in research/F9_ROUND35.md).
  AXIS 3 VERDICT: MATCH

== P7 recomputation: family-19 q = 9 clause table (CaseI98) ==
  q = 9: a98 = 11 * t - 1 ; b98 = 10 * t - 1 ; m98 = 2 * ((t - 1) / 2) - 2
         k98 = if L ≤ 10 * t - 2 then 0 else if L ≤ 20 * t - 3 then 1 else if L ≤ 30 * t - 4 then 2 else 3
  the twelve clause bodies are read from source and re-evaluated; each is
  checked against the template `k98 t L = 1 and j*t <= o and o <= m98 t + 1 + j*t`
  with o = L - (10t - 1), j = run index.  Template matched verbatim for all 12: True
  the mini reader re-parses every clause BODY from the source text (with `k98`/
  `m98` expanded from their own bodies) and agrees with the template arithmetic
  at all 48 sample points: True
  clause list lengths (east/north/west/south) : {'eastClauses98': 3, 'northClauses98': 3, 'westClauses98': 3, 'southClauses98': 3}
  pred98_clause_count = 12   [MEASUREMENT -- COUNTING, NOT COMPLETENESS]
    (the source states `COUNTING, NOT COMPLETENESS` itself; this file contains
     only the coarse band-1 prefix, so the number classifies nothing beyond it)
  FAM19_TMIN (12 published band-1 clauses) = 3   [MEASUREMENT]
    measured by a FULL scan of the band-1 slice at every t in [3,200]:
    clauses empty at some t : none
    so the published prefix imposes NO t-minimum of its own; the value 3 is
    the horizon `t >= 3` of the standing hypothesis, not a kill.
  FAM19_TMIN (full q=9 table) = 5   [EXTRAPOLATION]
    why it is an EXTRAPOLATION and not a measurement:
      m98 t at t = 3..6 : [0, 0, 2, 2]
      a full-table clause of shape `o <= m98 t + c` with c <= -1 is EMPTY
      exactly when m98 t = 0, i.e. at t = 3 and t = 4; the first t >= 4 with
      m98 t >= 1 is 5.  No such clause exists in the file (all 12 carry the
      guard `k98 t L = 1`), so the value is inherited by shape from
      families 17/18, not measured here.
      the looser shape `o <= m98 t` (c = 0) is first non-empty at t = 3, and it
      degenerates to the single offset o = 0 at t = 4 -- non-empty.  That is the
      whole difference between the two readings.
  t = 4 witness table recomputed (P7 published 43/47/51/55): {'clauseE_b1_r1': 43, 'clauseE_b1_r2': 47, 'clauseE_b1_r3': 51, 'clauseN_b1_r2': 47, 'clauseN_b1_r3': 51, 'clauseN_b1_r4': 55, 'clauseS_b1_r2': 47, 'clauseS_b1_r3': 51, 'clauseS_b1_r4': 55, 'clauseW_b1_r1': 43, 'clauseW_b1_r2': 47, 'clauseW_b1_r3': 51}
  UNVERIFIED beyond t = 200 (and for any band other than band 1: the
  file contains no such clause, so their emptiness is not measured at all).
  AXIS P7 VERDICT: MATCH

assertions: 72 PASS / 72 total  (positive 57/57, negative controls 15/15)
SELFTEST_PASS=72/72
C_LT_2_REFUTED=yes
AXIS A306CORE: MATCH
AXIS CUTFREE4: MATCH
AXIS LIVENESS: MATCH
AXIS P7: MATCH
TIER: EVIDENCE.  Nothing here enters the Lean trust base.
```

---

## 7. Self-test inventory — `SELFTEST_PASS=72/72`

**57 positive / 15 negative-control** assertions.

Positives include: verbatim source attestations of `turn`, `Direction.left/right`
(parsed as cycles), `lamPQ`, `Width`, `MatchAt` (all four equations),
`pref`, `CutFree`, `prefBlock`, `a296_evOd`, `a296_toBlock`,
`a296_cutFreeBelowDec`, `a296_cutFreeList`, the obligation body, and the
`a304`/`a305`/`a298` statements; the four routes and their three pairwise
agreements; the three closed-form regions; the first seven published numerals;
the doubling ratio on `8..20`; `first_break = 1` for all 91 pairs; the `C = 2`
maximum being exactly 0 on all 12 `b`; the `a/b ≥ 2` non-breaking check; the
`b ≤ 50` window-completeness measurement; the `n = 5 ≡ n = 6` structural
coincidence; positive density for `n = 2..8`; DP state saturation at 256; 7-bit
insufficiency at every `L ∈ [8,14]`; the exact minimal pair; both control
ledgers; and the whole P7 block.

The 15 negative controls each assert that a *wrong* variant genuinely fails:
`|cutFree 5 4| ≠ 16`, `|cutFree 5 20| ≠ 2^20`, `a/b = 1` breaks at `L = 1`,
`3/2` breaks inside the window, `5/2` never breaks, `101/51` does **not** break
inside `[8,40]` (so the window is not a complete refutation), odd widths match
nothing, `n = 6` is dead, `reverse_turn` is dead with 0 captured,
`inc_zero` is saturated, `all_words` / `complement_gate` are saturated, the
mini reader rejects malformed input, follows Lean precedence and Euclidean
division, `&&` binds looser than `≤`, and a wrong clause index gives a different
predicate.

---

**NOT licensed:** no trajectory assertion about the ant, no family-19 (q = 9)
proof, no `C < 2` theorem — this lane's output is EVIDENCE, and its one hard
mathematical product is a **refutation** (exact, at `L = 1`).
