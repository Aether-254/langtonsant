FILE=scripts/fam_census_round33.py LANE=F9 md5=ddf905024d657dd3e7a7a8419592d568

# Round 33 / lane F9 — independent re-derivation of the four hard numerals + one new measurement

**TIER: EVIDENCE — external exact computation, not a theorem.**
Nothing below is a Lean theorem, nothing entered the trust base, and **no
`.lean` file was written, compiled, modified or invoked** by this lane. No
`.olean` was read. This lane owns exactly two files:
`scripts/fam_census_round33.py` and this note.

Run it:

```
cd /root/langtonsant
python3 scripts/fam_census_round33.py --all
python3 scripts/fam_census_round33.py --selftest-only
python3 scripts/fam_census_round33.py --all --quiet
python3 scripts/fam_census_round33.py --quiet          # summary only
```

`--all` twice in a row is **byte-identical** (`cmp` clean / same md5
`c8280f6389544d3010898477e77e83da` on the two runs of this gate). Exit code is
`1` on any disagreement — verified by mutating a copy in `/tmp` (see §9).

Final observed self-test result:

```
assertions: 66 PASS / 66 total  (positive 52/52, negative controls 14/14)
SELFTEST_PASS=66/66
AXIS CUTFREE: MATCH
AXIS BREAK: MATCH
AXIS BAND1: MATCH
AXIS LADDER: MATCH
AXIS RATIO: MATCH
TIER: EVIDENCE.  Nothing here enters the Lean trust base.
```

`SELFTEST_PASS=<passed>/<total>` — the denominator is **P+N = 66**, not
`pos_pass`; this is the round-30/32 formatting trap and it is correct here.

---

## 0. Answers in one screen

| axis | claim measured this round | status |
| :--- | :--- | :--- |
| 1 | `cutFreeList 5 L` = **48, 96, 172, 344, 688, 1376, 2752, 5504, 11008, 22016, 44032** for `L = 6..16` | **MATCH** |
| 2 | `2·96 ≠ 172`; doubling for every `L ∈ 8..15`; **`L = 7 → 8` the unique break** on `6..16` | **MATCH** |
| 3 | band-1 self-loops = **0** for family 18 **and** family 19, `t ∈ [4,200]`, over **3,051,136** transitions | **MATCH** |
| 4 | first-4 thresholds **15 / 16 / 23 / 16**; blank first-5 = **23**; step ∈ {0,1} | **MATCH** |
| 5 | `len 9 = 2·len 8`, `len 10 = 2·len 9`, `172/96 = 43/24 < 2` | **MATCH** |

New numbers this round (no Lean counterpart anywhere in the tree):

* **`cutFreeList 5 15 = 22016`** and **`cutFreeList 5 16 = 44032`** — the two
  lengths the Lead had never enumerated;
* **band-1 no-self-loop at 1,445,192 + 1,605,944 transitions** (24.1× the
  Lead's 126,560) for families 18 and 19 with **zero** self-loops;
* **blank's first-6 = 28, first-7 = 30, first-8 = 38** horizons for `rUsedUpTo`
  (P6 lane cross-check).

---

## 1. Zero shared code, and how the source is actually read

This lane **imports no earlier census script** — not `fam_census_round31.py`,
not `fam_census_round32.py`, not `gate_round*.py`. Every definition is re-read
from the `.lean` **source text** and re-implemented here:

| object | source | how it is obtained |
| :--- | :--- | :--- |
| `turn`, `move`, `Direction.left/right`, `blank` | `LangtonsAnt.lean` | body parsed by an own tokenizer/Pratt parser; match tables of `left`/`right` read arm-by-arm |
| `a95,b95,m95,k95,cap95` | `CaseI95EighteenthFamilyPrefix.lean` | `def` bodies parsed and interpreted (Lean Euclidean `ediv`/`emod` implemented explicitly) |
| `a96,b96,m96,k96,cap96` | `CaseI96Family18Assembly.lean` | same |
| `lamPQ`, `succPQ` | `Structural34Q1.lean` | `lamPQ`'s four match arms parsed; `succPQ`'s body **asserted verbatim** — `(s.1 + lamPQ p q (turn c s.2), turn c s.2)` |
| `a296_evOd`, `a296_toBlock` | `A296CutFreeSurvivorType.lean` | asserted verbatim; `ev`/`od` split replicated by hand |
| `A234.pref`, `A243.prefBlock` | `A234…`, `A243…` | asserted verbatim (`take k` of each row) |
| `A219.MatchAt`, `Row.ones`, `Row.sgn`, `cnt`, `Width` | `A219Parity.lean` | body asserted verbatim; the four equations implemented literally, **and** the reduction to `sgn = 0 ∧ ones = k` (valid only for four identical rows) verified against them on every word of `L = 6..9`, `k = 1..8` |
| `A295.CutFreeBelow` | `A295CutFreenessWidthStructure.lean` | asserted verbatim (`∀ k, 1 ≤ k → k < n → ¬ MatchAt …`) |
| `SameEdge`, `firstVisitAt`, `freshLand`, `firstEdgeAt`, `vertsUpTo`, `edgesUpTo`, `VupTo`, `EupTo`, `qUsed`, `rUsedUpTo` | `r69_rank_defs.lean` | all ten bodies re-read and re-implemented literally (`rUsedUpTo = E + 1 - V`), and the identity `rUsedUpTo = qUsed` re-verified here rather than assumed |
| reference words | `LangtonsAnt.blank`, `Round142.sb`, `Round142.tb → Round92.twoBlack`, `Round142.tbd` | `State` records parsed: black-cell list, `pos`, `dir` |

Where a definition is interpreted rather than literally parsed (a match table,
a four-row equation), the **source text is asserted verbatim**, so an edit in
the `.lean` file breaks this script instead of silently moving its meaning.

Inputs read at gate time (md5 is a change detector, not an authenticity claim):

| file | md5 |
| :--- | :--- |
| `LangtonsAnt.lean` | `d8967292029e5c72a93a0792b445823c` |
| `persist-d/CaseI95EighteenthFamilyPrefix.lean` | `9534d5dbcbf5d8a26d687ef4660c702b` |
| `persist-d/CaseI96Family18Assembly.lean` | `700d4c0b5d7fc6f17b5e2d32fe854e15` |
| `persist-d/Structural34Q1.lean` | `1d63e1b421379f4fb9b1785ad477a62d` |
| `persist-a-width/A296CutFreeSurvivorType.lean` | `356e00e71652c7ccdeda48055456dcdb` |
| `persist-a-width/A219Parity.lean` | `f8b1045d9ad2c7a5ec6e7f2f859f7497` |
| `persist-a-width/A234AllEightN8Survivors.lean` | `c8732535e4455871739ba6e122177b49` |
| `persist-a-width/A243ArbitraryEvenTowerFamilies.lean` | `4f573fe8bbcde9314f71e78791fa0b6e` |
| `persist-a-width/A295CutFreenessWidthStructure.lean` | `021b511a6a990051ff0bd933812ce92f` |
| `persist-a-width/A297CutFreeDensityThreePoints.lean` | `36008f94bb33fa2f463b72dd4c586057` |
| `persist-a-width/A301CutFreeLowerBoundSharp.lean` | `72c081e6e42d5767e533a0b7fa56ab61` |
| `persist-a-width/A303CutFreeAsymptoticRatio.lean` (Lane P4, round 33) | `98a6f6692ff38ec6b49b65de643357f2` |
| `persist-c/r69_rank_defs.lean` | `c2208257be757921a3d981f5cc9f6500` |
| `persist-c/Round92TwoBlackProfile.lean` | `40be91c38a144053bc99c97274eac1ae` |
| `persist-c/Round141RankUsedPerWordThreshold.lean` | `81d05e32c43b13de78a2e53eb518757b` |
| `persist-c/Round142RankUsedUnboundedProof.lean` | `9412f70ba7127abaaec6864bf269d8ce` |

`research/CAMPAIGN_STATE.md` (the Lead's live journal) and the concurrent
P3/P4 deliverables are **not hashed** — their bytes move while lanes run, and
hashing them would make this report irreproducible for reasons unrelated to it.
`A303` is hashed only because its `.summary` had landed (bytes settled); while
it was in flight the md5 and line count were withheld on purpose, and no verdict
depends on that file in any case.

---

## 2. Axis 1 — `cutFreeList 5 L` beyond the measured range: **MATCH**

Transport implemented from the source: split the `L`-bit word into even-index
bits (`ev`) and odd-index bits (`od`), replicate the row `(ev, od)` four times,
prefix at half-width `k`, then `A219.MatchAt`; cut-free below `5` means *no*
matched prefix for `1 ≤ k < 5`. For the uniform block the four `MatchAt`
equations collapse to `sgn = 0 ∧ ones = k` (checked against the literal four
equations on every word of `L = 6..9`), so the whole decision depends on the
first `min(L, 8)` bits — which is exactly why the census doubles.

| `L` | enumerated | expected | |
| ---: | ---: | ---: | :--- |
| 6 | **48** | 48 | MATCH |
| 7 | **96** | 96 | MATCH |
| 8 | **172** | 172 | MATCH |
| 9 | **344** | 344 | MATCH |
| 10 | **688** | 688 | MATCH |
| 11 | **1376** | 1376 | MATCH |
| 12 | **2752** | 2752 | MATCH |
| 13 | **5504** | 5504 | MATCH |
| 14 | **11008** | 11008 | MATCH |
| **15** | **22016** | 22016 | MATCH — **first enumeration ever** |
| **16** | **44032** | 44032 | MATCH — **first enumeration ever** |

A genuinely independent **second path** (algebra, not enumeration) is printed
and asserted too. With 8 bits, the excluded sets are
`A = {b0≠b2 ∧ b1≠b3}` (64 words), `B = {2 of 4 even bits true ∧ 2 of 4 odd
bits true}` (36 words) and `A∩B` (16 words), giving
`256 − 64 − 36 + 16 = 172`, i.e. for `L ≥ 8`

```
|cutFreeList 5 L| = 2^L − 2^(L−2) − 20·2^(L−8) = 172·2^(L−8),
```

and for `L = 6, 7` (`k = 4` is width-impossible because `od.length < 4`)
`|cutFree| = 2^L − 2^(L−2) = 3·2^(L−2)`. Both closed forms agree with every
enumerated value, so the axis is confirmed by two independent routes.

---

## 3. Axis 2 — the doubling break: **MATCH**

```
2 * 96 = 192   vs   172      ->  equal? NO
len(L+1) = 2*len(L)  for L = 8..15 :  YES
L with len(L+1) != 2*len(L) on 6..16 :  [7]      (unique break)

6->7:x2  7->8:BREAK  8->9:x2  9->10:x2  10->11:x2  11->12:x2
12->13:x2  13->14:x2  14->15:x2  15->16:x2
```

So the *only* break on the tested range is `7 → 8`, exactly the half-width
threshold (`od.length = ⌊L/2⌋ ≥ 4 ⟺ L ≥ 8`) — the `k = 4` condition is
vacuous for `L ≤ 7` and live from `L = 8`. This agrees with the Lead's round-32
note ("attained iff `L ≤ 7`") and with A301/A303's append-invariance statement;
the numeral pair `(96, 172)` is now confirmed by direct enumeration on both
sides of the break.

---

## 4. Axis 3 — band-1 self-loop census: **MATCH (0 self-loops)**, and a **dead control** flagged

For each family the band sets are built by calling the **parsed** `k95`/`k96`
on every level of a window running well past band 1 (band 1 ends at `18t−3`
resp. `20t−3`, the scan window ends at `30t+10`), so band membership is decided
by the source definition, not by an algebraic shortcut. For each `t ∈ [4,200]`,
each band-1 level `L`, each of the 4 headings and each of the 2 colours, the
successor level `L + lamPQ a b (turn c d)` is recomputed and tested for
band-1 membership.

| family | source `k` | `b` | band-1 states `(t,L)` | tests `(t,L,dir,colour)` | successors still in band 1 |
| :--- | :--- | :--- | ---: | ---: | ---: |
| 18 (`q=8`) | `k95` (`a=10t−1, b=9t−1`) | `9t−1` | 180,649 | **1,445,192** | **0** |
| 19 (`q=9`) | `k96` (`a=11t−1, b=10t−1`) | `10t−1` | 200,743 | **1,605,944** | **0** |
| both | | | 381,392 | **3,051,136** | **0** |

3,051,136 tests = **24.1×** the Lead's earlier 126,560-transition enumeration,
and the per-`t` slice size is asserted to be exactly `b` (`9t−1` resp.
`10t−1`), so the enumeration provably is not a thin subset.

Structural reason (matches the P7 target `k97`-style statement): band `k` is
`[k·b, (k+1)·b − 1]`, i.e. of width `b`, while *both* step magnitudes are
`≥ b` (`a = b + t`, `b = b`). So `L ± b` and `L ± a` always leave band 1 —
`+b` lands in band 2, `+a` in band 2 or 3, `−b` and `−a` in band 0 (or a
negative level, which is not band 1 either).

### The commissioned reverse-turn self-check is **DEAD** — reported, not hidden

The brief asked for a reverse-turn mutant to prove the counter is live
*("confirm the count is no longer 0")*. It is **not** live:

```
reverse-turn control (turn(c,d) -> turn(!c,d)):
  family 18: loops 0 of 1445192
  family 19: loops 0 of 1605944
```

**Reversing `turn` cannot fire this particular check.** The census quantifies
over *all* four headings and *both* colours, and `turn(c,·)` is a bijection of
the heading set for each colour; reversing the turn table merely permutes the
eight `(colour, heading)` pairs. Hence the multiset of successor increments
`{+a, +a, +b, +b, −a, −a, −b, −b}` is invariant, and the count is invariant at
`0`. A control that cannot move is not evidence of a live test, so this lane
does **not** claim the reverse-turn test proves anything — it is recorded as a
dead control, and the assertion is written as "reverse-turn is also 0", not as
"reverse-turn is > 0".

A **live** control is supplied instead, mutating the increment *magnitudes*
(the only thing that can matter here). Replacing `(a, b, −a, −b)` with
`(b, 1, −b, −1)` on family 18 gives

```
loops 721,808 of 1,445,192      (0 < loops < total)
```

so the counter does register non-zero results, and it registers them
*partially* — it is graded, not an all-or-nothing switch. That, plus the
dead-control disclosure, is the honest substitute for the commissioned check.

---

## 5. Axis 4 — the `rUsedUpTo` ladder, `N = 0..60`: **MATCH**, with new data for P6

`rUsedUpTo`, `EupTo`, `VupTo`, `qUsed`, `freshLand`, `firstEdgeAt` are all
re-implemented literally from `r69_rank_defs.lean` (the ant itself from
`LangtonsAnt.lean`), and the four reference `State`s are parsed from their
sources rather than hardcoded.

| word | cells | first-4 | first-5 | first-6 | first-7 | first-8 |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| `blank` | — | **15** | **23** | **28** | **30** | **38** |
| `singleBlack(0,0)` | `(0,0)` | **16** | 24 | 29 | 31 | 39 |
| `twoBlack` | `(1,0),(2,0)` | **23** | 28 | 30 | 38 | 43 |
| `twoBlackDiag` | `(0,0),(1,1)` | **16** | 24 | 29 | 31 | 39 |

* first-4 recomputed `[15, 16, 23, 16]` = Round142's `T4_blank/T4_sb/T4_tb/T4_tbd`
  **read from the source abbrevs**, not from this note: MATCH.
* first-5 recomputed `[23, 24, 28, 24]` = Round142's `T5_*` abbrevs: MATCH
  (blank first-5 = **23**, as Round142 states).
* the whole `N = 0..24` rows are asserted equal to the **Round141 published
  table**, and the `N = 0..29` rows equal to the **Round142 published table** —
  an end-to-end check that the parsed words and the re-implemented rank agree
  with two other lanes' printed data, not just with each other.
* `rUsedUpTo == qUsed` re-verified on all four words for `N = 0..60` (the
  source identity, not assumed).
* the single-step law `rUsedUpTo(N+1) − rUsedUpTo(N) ∈ {0, 1}` holds for all
  four words over `N = 0..59` — **never `+2`**.
* **NEW (P6 cross-check): blank reaches 6 at `N = 28`, 7 at `N = 30`, 8 at
  `N = 38`.** Within the `N ≤ 60` window blank reaches 13, so all three are
  genuine thresholds and not "still below" markers. No Lean theorem states
  these three numbers; they are evidence only.

---

## 6. Axis 5 — the ratio layer commissioned for A303: **MATCH**

| claim | recomputed |
| :--- | :--- |
| `len 9 = 2·len 8` | `344 = 2·172` ✔ |
| `len 10 = 2·len 9` | `688 = 2·344` ✔ |
| transient `172/96` | `= 43/24 = 1.791666…`, exact `Fraction` |
| `172·2 < 96·4` | `344 < 384` ✔ (i.e. `172/96 < 2`) |
| density cross-multiplied | `64·172 = 11008 = 43·2^8` ✔ |
| pinch `2^(L−1) ≤ len ≤ 3·2^(L−1)`, `L = 6..16` | ✔, strict at `L = 8` (`128 < 172 < 384`) |
| ratio = 2 for every adjacent pair `L ≥ 9` | ✔ (a constant, not a limit) |

A303's file (`md5 98a6f669…`, `.summary` present at gate time) states exactly
`a303_ratio_eventually_two`, `a303_ratio_is_two`, `a303_len7 = 96`,
`172·2^(L−8)`, `172·96 < 96·192` and `64·len = 43·2^L`; the textual scan of
those literals is printed in section 0 of the run but is **informational only** —
this axis is asserted against **my own independent counts**, never against
another lane's file. (While A303 was still being written, this lane's output
correctly said "in flight, not recorded"; the file appeared *between two of my
own runs*, which is why presence handling is settle-aware.)

---

## 7. Axis ledger — what Lean has proved, what only this tool measured

Kernel-proved elsewhere (re-derived here, not trusted):

| numeral | Lean source |
| :--- | :--- |
| `48` at `L = 6` | A297 `a297_cutFree_count_L6` |
| `96` at `L = 7` | A303 `a303_len7` (kernel `decide` over `2^7`) |
| `172` at `L = 8` | A297 `a297_cutFree_count_L8` |
| `688` at `L = 10` | A296 `a296_card_cutFree_5_10` |
| `172·2^(L−8)` for all `L ≥ 8` | A301 `a301_cutFree_count_general`, A303 `a303_cutFree_count_general` |
| `len(L+1) = 2·len(L)` for `L ≥ 8` | A301/A303 append-invariance |
| first-4 = `15/16/23/16` | Round141/Round142 `decide` leaves |
| blank first-5 = `23` | Round142 `r142_blank_fifth_threshold` |
| step ∈ {0,1} | Round141 `r141_monotone_step`, Round142 |

EVIDENCE only — **no Lean theorem anywhere in the tree** states these, and this
lane does not promote them:

* `cutFreeList 5 9, 11, 12, 13, 14, 15, 16` as *enumerated data points*
  (the all-`L ≥ 8` law is proved, these particular numerals were never counted);
* the **band-1 no-self-loop census** for families 18 and 19 — the round-32 Lead
  note records that the CaseI95 class lemmas never assert band-1 closure, and
  the P7 deliverable (`CaseI97BandOneNoSelfLoop`) is the kernel counterpart and
  was not gated at the time of this run;
* **blank's first-6/7/8 horizons `28/30/38`**;
* the reverse-turn *deadness* observation and the magnitude-mutant liveness.

---

## 8. Self-test inventory — `SELFTEST_PASS=66/66`

**52 positive** and **14 negative/control** assertions. Beyond the five axis
verdicts, positive controls include: the `succPQ`/`turn`/`lamPQ`/`a296_evOd`/
`a296_toBlock`/`A295.CutFreeBelow`/`A219.MatchAt`/`Row.ones`/`Row.sgn`/
`A234.pref`/`A243.prefBlock` **source attestations** (verbatim, so an edit in
the `.lean` file fails this script instead of silently moving its meaning); the
`lamPQ` `(+p,+q,−p,−q)` table; `MatchAt`-on-four-identical-rows
`⟺ sgn=0 ∧ ones=k`; each of the eleven cut-free lengths individually; both
closed forms; each band-1 family; the per-`t` slice-size law; the four first-4
and first-5 thresholds against the source abbrevs; `rUsedUpTo == qUsed`; the
`N = 0..24` and `N = 0..29` published tables; blank's three new horizons; and
the five ratio facts.

Negative controls (each is a claim that a *wrong* variant genuinely fails):

| control | observed |
| :--- | :--- |
| cut-free with `n = 4` at `L = 8` | `192 ≠ 172` |
| cut-free with `n = 3` at `L = 8` | `≠ 172` |
| inverted gate (some `k` matches) at `L = 8` | `84 ≠ 172` |
| off-by-one on the two new lengths | `22016 ≠ 22017`, `44032 ≠ 44033` |
| the `7 → 8` doubling claim | `172 ≠ 192` |
| A297's refuted commission | `len 6 = 48 ≠ 43` |
| reverse-turn control | **dead**: also `0` (disclosed, §4) |
| magnitude mutant (live) | `721,808 > 0`, and `< total` |
| naive directed-edge counting `E = N` | first-4 `[13,10,14,10] ≠ [15,16,23,16]` |
| landing-only counting | first-4 `[5,6,4,6] ≠ [15,16,23,16]` |
| reversed-turn **ant** | first-4 `[15,16,19,21] ≠ [15,16,23,16]` |
| off-by-one on blank | `r(14) = 3`, so `T = 14` is refuted |
| expression reader | rejects `1 +`, `if`, `(1, 2`, `1 + + 2`, `1 2 )`, `* 3` |

Dead controls that were checked and are **printed rather than hidden**: the
`n = 6` cut-free mutant gives `172` at `L = 8` (`k = 5` is width-impossible, so
that mutant cannot fire), and the ev/od-swap transport is a symmetry of
`MatchAt` (`ones` is unchanged and `sgn` flips, and both `ones = k + sgn` and
`ones = k - sgn` are required), so it also gives `172`.

---

## 9. Failure path is real (verified, not asserted)

Exit code and loudness were verified on a **copy in `/tmp`** (the repo file was
never modified):

```
# wrong expectation: L = 15 -> 22017
   FAIL [POS] cutFreeList 5 15 has length 22017   22016
assertions: 65 PASS / 66 total  ...
SELFTEST_PASS=65/66
*** DISAGREEMENT *** failed assertions: ['cutFreeList 5 15 has length 22017']
EXIT=1

# wrong axis condition: band1 requires loops == 5
AXIS BAND1: *** DISAGREEMENT ***
*** DISAGREEMENT *** failed axes: ['band1']
EXIT=1
```

---

## 10. What this does **NOT** prove

1. **No proof.** Finite enumeration refutes or corroborates; it cannot prove.
   Nothing here is a Lean theorem and nothing entered the trust base.
2. **No Lean correctness judgement.** No `.lean` was compiled, no `.olean`
   read, no `lake build`, no `#print axioms`. This lane only says that the
   literal source text behaves as reported under an independent Python reader.
3. **The transport is the naive uniform one.** `48/96/172/…/44032` are for
   A296's `evOd`/`toBlock` (one row replicated four times). A richer
   word→block map — the one a genuine `C < 2` counting law would need — is
   untouched here, used or refuted by nothing in this note.
4. **Axis 3 is a finite window.** `t ∈ [4,200]` only. It is a strong
   corroboration of the general `omega` argument sketched in §4, not a
   substitute for a `∀ t ≥ 4` theorem.
5. **The reverse-turn control does not exist** for the band-1 check, by the
   symmetry explained in §4. Anyone re-reading the brief should not expect a
   non-zero reverse-turn count; the liveness proof used here is the magnitude
   mutant.
6. **Axis 4 is four words**, not all states. The universal all-state rank cap
   is already false on `blank`; the thresholds are per-word. blank's `6/7/8`
   horizons are inside `N ≤ 60` and make no claim about growth beyond it (the
   `∀ k` unboundedness question stays Round142's open `Prop`).
7. **`cap95`/`cap96` are inputs, not results**, where they are used at all
   (they are parsed and printed, but no verdict depends on the cap windows).
8. **A303 was written concurrently** with this lane. Its numerals agree with
   mine on every literal printed, but this lane did not compile or gate it, and
   no axis-5 assertion reads that file.
9. **Files.** Only `scripts/fam_census_round33.py` and this note were created.
   No `.lean`, no `.olean`, no build artifact, and no other repository file was
   touched; probes lived in `/tmp`.
