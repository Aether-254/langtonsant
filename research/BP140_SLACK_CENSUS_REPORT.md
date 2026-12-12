# BP140 - exhaustive slack census for the even-`m` port-voltage subclass

**Status:** numeric evidence only. This script does not invoke Lean, does not modify any `.lean` file, and makes no claim about the Lean kernel or about periods or parameter ranges outside the searched box.

**Target statement.** For the integer port system `(k,m,N,x)` with `x := v_N`, loads `(N, N+m, N+m, N)`, voltage law

```
v_N = x,   v_E = 2k+m-x,   v_S = x-m,   v_W = 2k-x
b   = baseBound k m = k + ceil(m/2)
V   = max(v_N,v_E,v_S,v_W)
slack = V - b
```

the tested subclass is

```
S = { m even,  b+N even,  v_N off the midpoint(s) }
```

with the midpoint(s) `{k+floor(m/2), k+ceil(m/2)}` (they coincide when `m` is even). The conjecture is `slack >= 2` on `S`. The same target parity statement is stated in `BP139WordLevelStrictness.lean`; the present file is an independent exhaustive census, not a re-check of the Lean development.

**Generator provenance.** The port-system generator, feasibility constraints, voltage law, word semantics and highway data are loaded verbatim from `scratch-codex/persist-bprime/bp137_voltage_probe.py` (`feasible_x`, `reconstruct`, `eval_instance`, `word_census`, `is_consistent`, `highway_rows`). The BP137 source is read and executed, not modified.

## 1. Search box and exact counts

Searched `k = 1..12`, `m = 1..12`, `N = 2..26`. A *system* is one admissible `(k,m,N,x)`; every `x` returned by `feasible_x` is enumerated, and `reconstruct` is required to succeed. No sampling is used.

| domain | systems | `(k,m,N)` classes | `(k,m)` pairs |
| :--- | ---: | ---: | ---: |
| all generator-feasible | 32580 | 2940 | 144 |
| word-admissible (`m <= 2k`) | 23070 | 2210 | 114 |

The second row is the subset satisfying BP137's `D9` (`m <= 2k`), the numerical domain of every `ConsistentWord` with diagonal drift. The first row additionally includes feasible port systems with `m > 2k`; those are not claimed to be realizable by words. Both are reported so that the census is explicit about its domain.

## 2. Slack histogram by `(m parity, b+N parity, midpoint class)`

The table is the full distribution of `slack` over all generator-feasible systems in the box. Column abbreviations: first letter = `m` parity (`E` even, `O` odd), second letter = `b+N` parity, suffix `-M` = midpoint, `-O` = off-midpoint.

### 2.1 Class summary

| class | systems | (k,m,N) classes | min slack | max slack |
| :--- | ---: | ---: | ---: | ---: |
| (even, even, midpoint) | 630 | 630 | 0 | 0 |
| (even, even, off-midpoint) | 7515 | 735 | 2 | 30 |
| (even, odd, midpoint) | 0 | 0 | - | - |
| (even, odd, off-midpoint) | 8145 | 735 | 1 | 31 |
| (odd, even, midpoint) | 630 | 630 | 0 | 0 |
| (odd, even, off-midpoint) | 7515 | 735 | 1 | 29 |
| (odd, odd, midpoint) | 665 | 665 | 0 | 0 |
| (odd, odd, off-midpoint) | 7480 | 724 | 1 | 30 |

### 2.2 Exact slack distribution

| slack | EE-M | EE-O | EO-M | EO-O | OE-M | OE-O | OO-M | OO-O | total |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 630 | 0 | 0 | 0 | 630 | 0 | 665 | 0 | 1925 |
| 1 | 0 | 0 | 0 | 1259 | 0 | 689 | 0 | 594 | 2542 |
| 2 | 0 | 1247 | 0 | 0 | 0 | 558 | 0 | 701 | 2506 |
| 3 | 0 | 0 | 0 | 1223 | 0 | 701 | 0 | 522 | 2446 |
| 4 | 0 | 1187 | 0 | 0 | 0 | 486 | 0 | 689 | 2362 |
| 5 | 0 | 0 | 0 | 1139 | 0 | 665 | 0 | 450 | 2254 |
| 6 | 0 | 1079 | 0 | 0 | 0 | 414 | 0 | 630 | 2123 |
| 7 | 0 | 0 | 0 | 1008 | 0 | 594 | 0 | 378 | 1980 |
| 8 | 0 | 936 | 0 | 0 | 0 | 342 | 0 | 558 | 1836 |
| 9 | 0 | 0 | 0 | 864 | 0 | 522 | 0 | 306 | 1692 |
| 10 | 0 | 792 | 0 | 0 | 0 | 270 | 0 | 486 | 1548 |
| 11 | 0 | 0 | 0 | 721 | 0 | 450 | 0 | 235 | 1406 |
| 12 | 0 | 651 | 0 | 0 | 0 | 201 | 0 | 414 | 1266 |
| 13 | 0 | 0 | 0 | 583 | 0 | 378 | 0 | 169 | 1130 |
| 14 | 0 | 517 | 0 | 0 | 0 | 139 | 0 | 342 | 998 |
| 15 | 0 | 0 | 0 | 454 | 0 | 306 | 0 | 112 | 872 |
| 16 | 0 | 394 | 0 | 0 | 0 | 88 | 0 | 270 | 752 |
| 17 | 0 | 0 | 0 | 337 | 0 | 235 | 0 | 67 | 639 |
| 18 | 0 | 284 | 0 | 0 | 0 | 49 | 0 | 201 | 534 |
| 19 | 0 | 0 | 0 | 235 | 0 | 169 | 0 | 34 | 438 |
| 20 | 0 | 191 | 0 | 0 | 0 | 22 | 0 | 139 | 352 |
| 21 | 0 | 0 | 0 | 152 | 0 | 112 | 0 | 13 | 277 |
| 22 | 0 | 119 | 0 | 0 | 0 | 7 | 0 | 88 | 214 |
| 23 | 0 | 0 | 0 | 91 | 0 | 67 | 0 | 3 | 161 |
| 24 | 0 | 68 | 0 | 0 | 0 | 1 | 0 | 49 | 118 |
| 25 | 0 | 0 | 0 | 49 | 0 | 34 | 0 | 0 | 83 |
| 26 | 0 | 34 | 0 | 0 | 0 | 0 | 0 | 22 | 56 |
| 27 | 0 | 0 | 0 | 22 | 0 | 13 | 0 | 0 | 35 |
| 28 | 0 | 13 | 0 | 0 | 0 | 0 | 0 | 7 | 20 |
| 29 | 0 | 0 | 0 | 7 | 0 | 3 | 0 | 0 | 10 |
| 30 | 0 | 3 | 0 | 0 | 0 | 0 | 0 | 1 | 4 |
| 31 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| **total** | 630 | 7515 | 0 | 8145 | 630 | 7515 | 665 | 7480 | **32580** |

The empty `(even, odd, midpoint)` column is structural: for even `m` the midpoint is `b`, while `v_N = x` has the parity of `N`, so `x = b` is impossible when `b+N` is odd. This is the numeric counterpart of BP137 fact F2; it is not a failure of any bound.

### 2.3 Same table restricted to the word-admissible subset

| slack | EE-M | EE-O | EO-M | EO-O | OE-M | OE-O | OO-M | OO-O | total |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 477 | 0 | 0 | 0 | 477 | 0 | 503 | 0 | 1457 |
| 1 | 0 | 0 | 0 | 950 | 0 | 522 | 0 | 447 | 1919 |
| 2 | 0 | 942 | 0 | 0 | 0 | 420 | 0 | 526 | 1888 |
| 3 | 0 | 0 | 0 | 916 | 0 | 523 | 0 | 390 | 1829 |
| 4 | 0 | 886 | 0 | 0 | 0 | 363 | 0 | 508 | 1757 |
| 5 | 0 | 0 | 0 | 841 | 0 | 488 | 0 | 333 | 1662 |
| 6 | 0 | 794 | 0 | 0 | 0 | 306 | 0 | 458 | 1558 |
| 7 | 0 | 0 | 0 | 734 | 0 | 431 | 0 | 276 | 1441 |
| 8 | 0 | 680 | 0 | 0 | 0 | 249 | 0 | 401 | 1330 |
| 9 | 0 | 0 | 0 | 620 | 0 | 374 | 0 | 219 | 1213 |
| 10 | 0 | 566 | 0 | 0 | 0 | 192 | 0 | 344 | 1102 |
| 11 | 0 | 0 | 0 | 507 | 0 | 317 | 0 | 163 | 987 |
| 12 | 0 | 455 | 0 | 0 | 0 | 138 | 0 | 287 | 880 |
| 13 | 0 | 0 | 0 | 399 | 0 | 260 | 0 | 112 | 771 |
| 14 | 0 | 351 | 0 | 0 | 0 | 91 | 0 | 230 | 672 |
| 15 | 0 | 0 | 0 | 300 | 0 | 203 | 0 | 70 | 573 |
| 16 | 0 | 258 | 0 | 0 | 0 | 55 | 0 | 173 | 486 |
| 17 | 0 | 0 | 0 | 213 | 0 | 147 | 0 | 40 | 400 |
| 18 | 0 | 177 | 0 | 0 | 0 | 30 | 0 | 119 | 326 |
| 19 | 0 | 0 | 0 | 139 | 0 | 96 | 0 | 20 | 255 |
| 20 | 0 | 110 | 0 | 0 | 0 | 14 | 0 | 72 | 196 |
| 21 | 0 | 0 | 0 | 80 | 0 | 54 | 0 | 8 | 142 |
| 22 | 0 | 59 | 0 | 0 | 0 | 5 | 0 | 36 | 100 |
| 23 | 0 | 0 | 0 | 38 | 0 | 24 | 0 | 2 | 64 |
| 24 | 0 | 25 | 0 | 0 | 0 | 1 | 0 | 12 | 38 |
| 25 | 0 | 0 | 0 | 12 | 0 | 6 | 0 | 0 | 18 |
| 26 | 0 | 6 | 0 | 0 | 0 | 0 | 0 | 0 | 6 |
| **total** | 477 | 5309 | 0 | 5749 | 477 | 5309 | 503 | 5246 | **23070** |

## 3. The even-`m`, `b+N` even, off-midpoint subclass `S`

| subset | systems | (k,m,N) classes | slack<2 | slack=2 | slack>2 | max slack |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| all generator-feasible | 7515 | 735 | 0 | 1247 | 6268 | 30 |

Extremal member of this subset: (k=1, m=10, N=26, x=v_N=-24); a=6, b=6, v=(-24, 36, -34, 26), V=36, slack=30, class=(even, even, off-midpoint).

| subset | systems | (k,m,N) classes | slack<2 | slack=2 | slack>2 | max slack |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| word-admissible (m <= 2k) | 5309 | 553 | 0 | 942 | 4367 | 26 |

Extremal member of this subset: (k=1, m=2, N=26, x=v_N=-24); a=2, b=2, v=(-24, 28, -26, 26), V=28, slack=26, class=(even, even, off-midpoint).

**Counterexamples to `slack >= 2` on `S`: none.** The count is zero for both the full generator-feasible box and the word-admissible subset. This is an exhaustive negative within the box, not a proof beyond it.

`slack = 2` occurs and `slack > 2` occurs on `S`; the bound `slack >= 2` is therefore not the exact value on every member of the subclass. The table above gives the observed counts and the observed maximum.

## 4. Overall observed extrema

| domain | max slack | systems at max | extremal example |
| :--- | ---: | ---: | :--- |
| all generator-feasible | 31 | 1 | (k=1, m=12, N=26, x=v_N=-24); a=7, b=7, v=(-24, 38, -36, 26), V=38, slack=31, class=(even, odd, off-midpoint) |
| word-admissible (`m <= 2k`) | 26 | 6 | (k=1, m=2, N=26, x=v_N=-24); a=2, b=2, v=(-24, 28, -26, 26), V=28, slack=26, class=(even, even, off-midpoint) |

These are observed maxima on the finite box. They are driven by the truncation of the admissible `x`-window near `x = -N` (or `x = N`), not by a failure of the lower bound. No statement is made about larger `k`, `m`, or `N`.

## 5. Word level

All `2^P` words were tested for even `P <= 12` using BP137's `is_consistent`; a *diagonal* word is one with `wordDrift = (m,-m)` and `m > 0`.

| P | all words | consistent | consistent diagonal |
| ---: | ---: | ---: | ---: |
| 2 | 4 | 0 | 0 |
| 4 | 16 | 0 | 0 |
| 6 | 64 | 0 | 0 |
| 8 | 256 | 0 | 0 |
| 10 | 1024 | 0 | 0 |
| 12 | 4096 | 0 | 0 |

**Result:** over 5460 words and all even `P <= 12`, there are 0 consistent words and **zero** consistent diagonal words. Consequently there is no word-level `(k,m,N,v,slack)` row to report for this range: the diagonal-word set is empty, so the question of its slack class does not arise there. This agrees with the known fact stated for `P <= 12`.


### 5.1 The certified 104-step highway rotations

Using BP137's `highway_rows()`: 104 rotations were examined, 104 are consistent, 25 have diagonal drift, and 79 are consistent but not diagonal-drift (so the diagonal-`m` formula does not apply to them).

| copies | m | k | v | N | slack | midpoint? | b+N parity | failed checks |
| ---: | ---: | ---: | :--- | ---: | ---: | :--- | ---: | :--- |
| 25 | 2 | 3 | (3, 5, 1, 3) | 25 | 1 | no | 1 | none |

**Does the stated known fact still hold?** The `P <= 12` part yes: zero consistent diagonal words. For the highway part, this generator finds 104 consistent rotations, of which **25** are diagonal-drift; all 25 have the same census `k=3, m=2, v=(3,5,1,3), N=25`, are off the midpoint, and have `slack=1`. Thus all 25 diagonal highway rotations are strict-class with slack 1. The other 79 consistent rotations are not diagonal-drift and are outside the model in which `m` and `slack` are defined. The script does **not** enumerate all `2^104` words, so it does not independently prove that no other `P=104` word exists; it only re-checks the known rotations.

**Literal wording caveat.** The phrase `only 104 rotations of the standard highway, all strict-class with slack 1` is not reproduced literally: this generator finds **104 consistent rotations**, but only **25** of them are diagonal-drift, and it is those 25 that carry the diagonal `(m,k,N,v,slack)` census with `slack=1`. The other 79 are consistent words without diagonal drift, so the diagonal model assigns them no `m` and no `slack`. The count 104 is therefore the number of consistent rotations, not the number of diagonal ones. No contradiction is observed, but the distinction is stated explicitly.

## 6. Verdict, separated by epistemic status

### (a) Exhaustively verified in this box

- Search box `k=1..12`, `m=1..12`, `N=2..26`: **32580** generator-feasible systems, **2940** `(k,m,N)` classes, **144** `(k,m)` pairs.
- Word-admissible subset (`m <= 2k`): **23070** systems, **2210** classes, **114** pairs.
- On `S` (even `m`, `b+N` even, off-midpoint): **7515** systems / **735** classes in the full box, and **5309** systems / **553** classes in the word-admissible subset.
- Counterexamples to `slack >= 2` on `S`: **0** in the full box and **0** in the word-admissible subset. No counterexample rows are printed.
- `slack = 2` occurs on `S` in **1247** full-box systems (**942** word-admissible); `slack > 2` occurs in **6268** full-box systems (**4367** word-admissible). The observed subclass maxima are **30** and **26** respectively.
- Overall observed maxima: **31** (full box) and **26** (word-admissible), with the extremal examples in section 4.
- Word level: all **5460** words for even `P <= 12` checked; **0** consistent, **0** consistent diagonal. All **25** diagonal highway rotations have `slack=1` and are off-midpoint.

### (b) Extrapolated / not verified here

- No sampling or extrapolation is used inside the box; every admissible `x` from the BP137 generator is enumerated.
- The parity explanation `even m, b+N even, x != b ==> x-b` even, hence `slack = |x-b| >= 2` is an algebraic reading of the voltage law. The census confirms it numerically, but this report does not formalize it.
- Nothing is claimed for `k > 12`, `m > 12`, `N > 26`, for odd periods `P` beyond the checked words, for even `P > 12`, or for `P = 104` beyond the known 104 rotations.
- No claim is made about which abstract port systems are realizable by actual `Nat -> Bool` words. The word-admissible flag only imposes the numeric condition `m <= 2k`.

### (c) Where the conjecture fails

**No failure found in the searched box:** zero counterexamples to `slack >= 2` on `S`, in both the full generator-feasible box and the word-admissible subset. This is a negative exhaustive search result, not a proof for larger parameters.

The only structural caveat is the empty `(even, b+N odd, midpoint)` cell: it is impossible because `v_N` and `N` have the same parity, while the midpoint `b` has the opposite parity when `b+N` is odd. That is not a counterexample; it is the parity fact behind BP137's `(even, b+N odd)` class having no attaining midpoint.

## 7. Reproduce

```
cd /root/langtonsant
python3 scratch-codex/persist-bprime/bp140_slack_census.py
```

Runtime on this run: **0.94 s** (well under the 6-minute budget).

## 8. Trust boundary

This is numerical evidence, not a proof. It can falsify the target by exhibiting an admissible counterexample (none was found) and it corroborates the target by exhaustive enumeration of the reduced integer port systems. It says nothing about the Lean kernel, and it does not establish that the enumerated abstract systems are realized by actual words. A surviving finite search is not a theorem.

