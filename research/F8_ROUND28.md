LANE=F9 FILE=scripts/fam17_witness_census_round28.py
# ROUND 28 — lane F9: the explicit-witness inventory for family 17 (`q = 7`), 72/72

> **One-line result.** Every one of the **72** `pred90` classes now has a concrete,
> deterministically chosen inhabitant `(t, L, c)`: **INHABITED = 72/72**, all `STRONG`
> (four independent confirmations, zero degenerate witnesses), **CLAUSE_MATCH = 72/72**.
> The whole table inhabits at `t = 4` except `N/b3/B` and `W/b2/A_m-1`, which need `t = 5`
> because their own clause is *arithmetically empty* at `t = 4`.
> **`pred90`'s bytes are unchanged since before round-27's run** (parse diff: IDENTICAL),
> so round-27's "exact" verdict stands — but round-27's *file-level* premise does not:
> the head module was split after its measurement, and round-27's own self-test T9
> (`71 theorems in the head`) now **fails** (`60`). Both facts are reported below, loudly.

Two files written, and only these two: `scripts/fam17_witness_census_round28.py` (new) and
this file. No `.lean` edit, no `lake build`, no Lean invocation, no compile, no
`git add/commit`, no write to `research/CAMPAIGN_STATE.md`, no `pkill`, no network, no RNG.

---

## 0. TIER statement (first, as always)

> **TIER: EVIDENCE.** Everything below is external exhaustive computation on
> `t = 4..14`, outside the Lean kernel. It is not a theorem, not `native_decide`,
> and it adds nothing to the Lean trust base. **An inhabitant found this way is
> NOT a kernel `∃`** and must never be cited as one (§8). `t > 14` is untouched.

---

## 1. What the tool is, and the read-only proof

`scripts/fam17_witness_census_round28.py` (stdlib only, ~1.3–2.0 s end-to-end,
two consecutive runs **byte-identical**, no clock in the output).

Per class = per clause of `pred90`, parsed **out of the `.lean` text** (split on `∨`,
then `∧`, then a recursive-descent parser into exact integer linear forms over
`(1, t, L, m86 t)`; never hand-transcribed, so a transcription slip cannot fake
agreement), it computes:

1. **the candidate** — the lexicographically smallest `(t, L, c)` with `t` ascending over
   `4..14`, then `L` ascending over `0..cap86 t`, then `c = false` before `c = true`, such
   that the clause fires at `(t, L)` **and** that colour's `succPQ` successor stays inside
   `[0, cap86 t]` (`hleg`). Ties are impossible: the table is a function of the bytes alone;
2. **four independent confirmations** (§3); 3. **degeneracy flags** (§4).

### 1.1 Read-only, proved from this file's own AST

`--readonly-check` parses *this* script with `ast` and asserts (a) every `open(...)`
call carries mode `'r'`/`'rb'` (absent mode = `'r'`), and (b) no write / spawn / network
sink is called anywhere and no write/network module is imported:

```
== AST read-only proof for fam17_witness_census_round28.py ==
   open() calls: 10  -- modes: r,r,r,r,r,r,r,rb,rb,rb (lines 478 508 583 968 1046 1096
                       1548 1561 1577 1578)          violations: 0
   imports: __future__, argparse, ast, collections, hashlib, importlib.util, os, re, sys, time
   write/net modules imported: 0
```

*TIER: EVIDENCE.* The proof is also an assertion inside the self-test suite (T13), so a
future edit that opens a file for writing fails the run instead of silently writing.
Importing the round-27 scripts (for the parse diff) is done with
`sys.dont_write_bytecode = True`, so no `.pyc` lands outside this lane either
(verified: `scripts/__pycache__` is byte-identical before/after a run).

---

## 2. THE INVENTORY (deliverables 1 + 2)

### 2.1 Aggregates

*TIER: EVIDENCE.*

| metric | value |
|:--|--:|
| classes = `pred90` clauses (17 E + 19 N + 17 W + 19 S) | **72** |
| owning theorems (`49` head `case91_*` + `11` tail `case91_*` + `12` `case90_*`) | **72** |
| classes with an explicit candidate triple | **72 / 72** |
| **`INHABITED`** = `STRONG` (all four confirmations, no degeneracy) | **72 / 72** |
| `WEAK` (flagged, *not* counted) | **0** |
| `DEAD` (no candidate at all) | **0** |
| **`CLAUSE_MATCH`** (hypothesis atoms hold at the candidate AND its referenced clause fires) | **72 / 72** |
| candidates at `t = 4` / at `t = 5` ; colour `false` / `true` | **70 / 2** ; **54 / 18** |
| candidates exactly at `L = cap86 t` ; at `L = 0` ; with `o = 0` | **1** (`E/b3/B#16`, `L = 97`, still legal) ; **1** (`S/b0/A#0`, needs `c = true`) ; **5** |
| classes needing a *larger* `t` than 4 | **2** (`N/b3/B`, `W/b2/A_m-1`; both arithmetic-empty at `t = 4`) |
| clause labels differing from round-27's published `§2.2` table | **0 / 72** |

### 2.2 The table

Reading: `o_k = L − k·(8t−1)` is the offset inside band `k = k86 t L`;
`checks` = `C`lause fires / `H`ypothesis atoms of the owning theorem hold /
`B`FS-reachable / `S`uccessor in `pred90` and `phi86` advances.
The clause column is the **verbatim source text** of that clause (abbreviated by `o_k`).

*TIER: EVIDENCE.*

| # | class | owning theorem | t | L | c | o = L − k·b | checks | clause (exact, from source) | verdict |
|--:|:--|:--|--:|--:|:--|--:|:--|:--|:--|
| 1 | `E/b1/r1#0` | `case91_E_b1_r1` | 4 | 35 | false | 4 | `CHBS` | `k86 t L = 1 ∧ t ≤ o1 ∧ o1 ≤ m86 t + 1 + 1 * t ∧ (o1 + 1 * t) % 2 = 0` | STRONG |
| 2 | `E/b1/r2#1` | `case91_E_b1_r2` | 4 | 39 | false | 8 | `CHBS` | `k86 t L = 1 ∧ 2 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 2 * t ∧ (o1 + 2 * t) % 2 = 0` | STRONG |
| 3 | `E/b1/r3#2` | `case91_E_b1_r3` | 4 | 43 | false | 12 | `CHBS` | `k86 t L = 1 ∧ 3 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 3 * t ∧ (o1 + 3 * t) % 2 = 0` | STRONG |
| 4 | `E/b1/r4#3` | `case90_E_b1_r4` | 4 | 47 | false | 16 | `CHBS` | `k86 t L = 1 ∧ 4 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 4 * t ∧ (o1 + 4 * t) % 2 = 0` | STRONG |
| 5 | `E/b1/r5#4` | `case90_E_b1_r5` | 4 | 51 | false | 20 | `CHBS` | `k86 t L = 1 ∧ 5 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 5 * t ∧ (o1 + 5 * t) % 2 = 0` | STRONG |
| 6 | `E/b1/r6#5` | `case90_E_b1_r6` | 4 | 55 | false | 24 | `CHBS` | `k86 t L = 1 ∧ 6 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 6 * t ∧ (o1 + 6 * t) % 2 = 0` | STRONG |
| 7 | `E/b1/r7#6` | `case90_E_b1_r7` | 4 | 59 | false | 28 | `CHBS` | `k86 t L = 1 ∧ 7 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 7 * t ∧ (o1 + 7 * t) % 2 = 0` | STRONG |
| 8 | `E/b2/A#7` | `case91_E_b2_A` | 4 | 63 | false | 1 | `CHBS` | `k86 t L = 2 ∧ 0 ≤ o2 ∧ o2 ≤ m86 t + 1 ∧ (o2) % 2 = 1` | STRONG |
| 9 | `E/b2/r1#8` | `case91_E_b2_r1` | 4 | 67 | false | 5 | `CHBS` | `k86 t L = 2 ∧ t ≤ o2 ∧ o2 ≤ m86 t + 1 + 1 * t ∧ (o2 + 1 * t) % 2 = 1` | STRONG |
| 10 | `E/b2/r2#9` | `case91_E_b2_r2` | 4 | 69 | false | 7 | `CHBS` | `k86 t L = 2 ∧ 2 * t - 1 ≤ o2 ∧ o2 ≤ m86 t + 1 + 2 * t ∧ (o2 + 2 * t) % 2 = 1` | STRONG |
| 11 | `E/b2/r3#10` | `case91_E_b2_r3` | 4 | 73 | false | 11 | `CHBS` | `k86 t L = 2 ∧ 3 * t - 1 ≤ o2 ∧ o2 ≤ m86 t + 1 + 3 * t ∧ (o2 + 3 * t) % 2 = 1` | STRONG |
| 12 | `E/b2/r4#11` | `case91_E_b2_r4` | 4 | 77 | false | 15 | `CHBS` | `k86 t L = 2 ∧ 4 * t - 1 ≤ o2 ∧ o2 ≤ m86 t + 1 + 4 * t ∧ (o2 + 4 * t) % 2 = 1` | STRONG |
| 13 | `E/b2/r5#12` | `case91_E_b2_r5` | 4 | 81 | false | 19 | `CHBS` | `k86 t L = 2 ∧ 5 * t - 1 ≤ o2 ∧ o2 ≤ m86 t + 1 + 5 * t ∧ (o2 + 5 * t) % 2 = 1` | STRONG |
| 14 | `E/b2/r6#13` | `case91_E_b2_r6` | 4 | 85 | false | 23 | `CHBS` | `k86 t L = 2 ∧ 6 * t - 1 ≤ o2 ∧ o2 ≤ m86 t + 1 + 6 * t ∧ (o2 + 6 * t) % 2 = 1` | STRONG |
| 15 | `E/b2/r7#14` | `case91_E_b2_r7` | 4 | 89 | false | 27 | `CHBS` | `k86 t L = 2 ∧ 7 * t - 1 ≤ o2 ∧ o2 ≤ m86 t + 1 + 7 * t ∧ (o2 + 7 * t) % 2 = 1` | STRONG |
| 16 | `E/b3/A_m2#15` | `case91_E_b3_A_m2` | 4 | 93 | false | 0 | `CHBS` | `k86 t L = 3 ∧ 0 ≤ o3 ∧ o3 ≤ m86 t + 2 ∧ (o3) % 2 = 0` | STRONG |
| 17 | `E/b3/B#16` | `case91_E_b3_B` | 4 | 97 | false | 4 | `CHBS` | `k86 t L = 3 ∧ t ≤ o3 ∧ o3 ≤ t + m86 t ∧ (o3 + t) % 2 = 0` | STRONG |
| 18 | `N/b1/A#0` | `case91_N_b1_A` | 4 | 32 | false | 1 | `CHBS` | `k86 t L = 1 ∧ 0 ≤ o1 ∧ o1 ≤ m86 t + 1 ∧ (o1) % 2 = 1` | STRONG |
| 19 | `N/b1/eq#1` | `case91_N_b1_eq` | 4 | 34 | false | 3 | `CHBS` | `k86 t L = 1 ∧ o1 = t - 1` | STRONG |
| 20 | `N/b1/r1#2` | `case91_N_b1_r1` | 4 | 36 | false | 5 | `CHBS` | `k86 t L = 1 ∧ t ≤ o1 ∧ o1 ≤ m86 t + 1 + 1 * t ∧ (o1 + 1 * t) % 2 = 1` | STRONG |
| 21 | `N/b1/r2#3` | `case91_N_b1_r2` | 4 | 38 | false | 7 | `CHBS` | `k86 t L = 1 ∧ 2 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 2 * t ∧ (o1 + 2 * t) % 2 = 1` | STRONG |
| 22 | `N/b1/r3#4` | `case91_N_b1_r3` | 4 | 42 | false | 11 | `CHBS` | `k86 t L = 1 ∧ 3 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 3 * t ∧ (o1 + 3 * t) % 2 = 1` | STRONG |
| 23 | `N/b1/r4#5` | `case91_N_b1_r4` | 4 | 46 | false | 15 | `CHBS` | `k86 t L = 1 ∧ 4 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 4 * t ∧ (o1 + 4 * t) % 2 = 1` | STRONG |
| 24 | `N/b1/r5#6` | `case90_N_b1_r5` | 4 | 50 | false | 19 | `CHBS` | `k86 t L = 1 ∧ 5 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 5 * t ∧ (o1 + 5 * t) % 2 = 1` | STRONG |
| 25 | `N/b1/r6#7` | `case90_N_b1_r6` | 4 | 54 | false | 23 | `CHBS` | `k86 t L = 1 ∧ 6 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 6 * t ∧ (o1 + 6 * t) % 2 = 1` | STRONG |
| 26 | `N/b1/r7#8` | `case91_N_b1_r7` | 4 | 58 | false | 27 | `CHBS` | `k86 t L = 1 ∧ 7 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 7 * t ∧ (o1 + 7 * t) % 2 = 1` | STRONG |
| 27 | `N/b2/A#9` | `case91_N_b2_A` | 4 | 62 | false | 0 | `CHBS` | `k86 t L = 2 ∧ 0 ≤ o2 ∧ o2 ≤ m86 t + 1 ∧ (o2) % 2 = 0` | STRONG |
| 28 | `N/b2/r1#10` | `case91_N_b2_r1` | 4 | 66 | true | 4 | `CHBS` | `k86 t L = 2 ∧ t ≤ o2 ∧ o2 ≤ m86 t + 1 + 1 * t ∧ (o2 + 1 * t) % 2 = 0` | STRONG |
| 29 | `N/b2/r2#11` | `case91_N_b2_r2` | 4 | 70 | true | 8 | `CHBS` | `k86 t L = 2 ∧ 2 * t - 1 ≤ o2 ∧ o2 ≤ m86 t + 1 + 2 * t ∧ (o2 + 2 * t) % 2 = 0` | STRONG |
| 30 | `N/b2/r3#12` | `case91_N_b2_r3` | 4 | 74 | true | 12 | `CHBS` | `k86 t L = 2 ∧ 3 * t - 1 ≤ o2 ∧ o2 ≤ m86 t + 1 + 3 * t ∧ (o2 + 3 * t) % 2 = 0` | STRONG |
| 31 | `N/b2/r4#13` | `case91_N_b2_r4` | 4 | 78 | true | 16 | `CHBS` | `k86 t L = 2 ∧ 4 * t - 1 ≤ o2 ∧ o2 ≤ m86 t + 1 + 4 * t ∧ (o2 + 4 * t) % 2 = 0` | STRONG |
| 32 | `N/b2/r5#14` | `case91_N_b2_r5` | 4 | 82 | true | 20 | `CHBS` | `k86 t L = 2 ∧ 5 * t - 1 ≤ o2 ∧ o2 ≤ m86 t + 1 + 5 * t ∧ (o2 + 5 * t) % 2 = 0` | STRONG |
| 33 | `N/b2/r6#15` | `case91_N_b2_r6` | 4 | 86 | true | 24 | `CHBS` | `k86 t L = 2 ∧ 6 * t - 1 ≤ o2 ∧ o2 ≤ m86 t + 1 + 6 * t ∧ (o2 + 6 * t) % 2 = 0` | STRONG |
| 34 | `N/b2/r7#16` | `case91_N_b2_r7` | 4 | 90 | true | 28 | `CHBS` | `k86 t L = 2 ∧ 7 * t - 1 ≤ o2 ∧ o2 ≤ m86 t + 1 + 7 * t ∧ (o2 + 7 * t) % 2 = 0` | STRONG |
| 35 | `N/b3/A#17` | `case91_N_b3_A` | 4 | 94 | true | 1 | `CHBS` | `k86 t L = 3 ∧ 0 ≤ o3 ∧ o3 ≤ m86 t + 1 ∧ (o3) % 2 = 1` | STRONG |
| 36 | `N/b3/B#18` | `case91_N_b3_B` | 5 | 123 | true | 6 | `CHBS` | `k86 t L = 3 ∧ t ≤ o3 ∧ o3 ≤ t + m86 t ∧ (o3 + t) % 2 = 1` | STRONG |
| 37 | `W/b0/A#0` | `case91_W_b0_A` | 4 | 1 | false | 1 | `CHBS` | `k86 t L = 0 ∧ 0 ≤ L ∧ L ≤ m86 t + 1 ∧ (L) % 2 = 1` | STRONG |
| 38 | `W/b0/r1#1` | `case91_W_b0_r1` | 4 | 3 | false | 3 | `CHBS` | `k86 t L = 0 ∧ 1 * t - 1 ≤ L ∧ L ≤ m86 t + 1 + 1 * t ∧ (L + 1 * t) % 2 = 1` | STRONG |
| 39 | `W/b0/r2#2` | `case91_W_b0_r2` | 4 | 7 | false | 7 | `CHBS` | `k86 t L = 0 ∧ 2 * t - 1 ≤ L ∧ L ≤ m86 t + 1 + 2 * t ∧ (L + 2 * t) % 2 = 1` | STRONG |
| 40 | `W/b0/r3#3` | `case91_W_b0_r3` | 4 | 11 | false | 11 | `CHBS` | `k86 t L = 0 ∧ 3 * t - 1 ≤ L ∧ L ≤ m86 t + 1 + 3 * t ∧ (L + 3 * t) % 2 = 1` | STRONG |
| 41 | `W/b0/r4#4` | `case91_W_b0_r4` | 4 | 15 | false | 15 | `CHBS` | `k86 t L = 0 ∧ 4 * t - 1 ≤ L ∧ L ≤ m86 t + 1 + 4 * t ∧ (L + 4 * t) % 2 = 1` | STRONG |
| 42 | `W/b0/r5#5` | `case91_W_b0_r5` | 4 | 19 | false | 19 | `CHBS` | `k86 t L = 0 ∧ 5 * t - 1 ≤ L ∧ L ≤ m86 t + 1 + 5 * t ∧ (L + 5 * t) % 2 = 1` | STRONG |
| 43 | `W/b0/r6#6` | `case91_W_b0_r6` | 4 | 23 | false | 23 | `CHBS` | `k86 t L = 0 ∧ 6 * t - 1 ≤ L ∧ L ≤ m86 t + 1 + 6 * t ∧ (L + 6 * t) % 2 = 1` | STRONG |
| 44 | `W/b0/r7#7` | `case91_W_b0_r7` | 4 | 27 | false | 27 | `CHBS` | `k86 t L = 0 ∧ 7 * t - 1 ≤ L ∧ L ≤ m86 t + 1 + 7 * t ∧ (L + 7 * t) % 2 = 1` | STRONG |
| 45 | `W/b1/A#8` | `case91_W_b1_A` | 4 | 31 | false | 0 | `CHBS` | `k86 t L = 1 ∧ 0 ≤ o1 ∧ o1 ≤ m86 t + 1 ∧ (o1) % 2 = 0` | STRONG |
| 46 | `W/b1/r1#9` | `case91_W_b1_r1` | 4 | 35 | false | 4 | `CHBS` | `k86 t L = 1 ∧ t ≤ o1 ∧ o1 ≤ m86 t + 1 + 1 * t ∧ (o1 + 1 * t) % 2 = 0` | STRONG |
| 47 | `W/b1/r2#10` | `case91_W_b1_r2` | 4 | 39 | false | 8 | `CHBS` | `k86 t L = 1 ∧ 2 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 2 * t ∧ (o1 + 2 * t) % 2 = 0` | STRONG |
| 48 | `W/b1/r3#11` | `case91_W_b1_r3` | 4 | 43 | false | 12 | `CHBS` | `k86 t L = 1 ∧ 3 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 3 * t ∧ (o1 + 3 * t) % 2 = 0` | STRONG |
| 49 | `W/b1/r4#12` | `case90_W_b1_r4` | 4 | 47 | false | 16 | `CHBS` | `k86 t L = 1 ∧ 4 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 4 * t ∧ (o1 + 4 * t) % 2 = 0` | STRONG |
| 50 | `W/b1/r5#13` | `case90_W_b1_r5` | 4 | 51 | false | 20 | `CHBS` | `k86 t L = 1 ∧ 5 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 5 * t ∧ (o1 + 5 * t) % 2 = 0` | STRONG |
| 51 | `W/b1/r6#14` | `case90_W_b1_r6` | 4 | 55 | false | 24 | `CHBS` | `k86 t L = 1 ∧ 6 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 6 * t ∧ (o1 + 6 * t) % 2 = 0` | STRONG |
| 52 | `W/b1/r7#15` | `case90_W_b1_r7` | 4 | 59 | false | 28 | `CHBS` | `k86 t L = 1 ∧ 7 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 7 * t ∧ (o1 + 7 * t) % 2 = 0` | STRONG |
| 53 | `W/b2/A_m-1#16` | `case91_W_b2_A` | 5 | 79 | false | 1 | `CHBS` | `k86 t L = 2 ∧ 0 ≤ o2 ∧ o2 ≤ m86 t - 1 ∧ (o2) % 2 = 1` | STRONG |
| 54 | `S/b0/A#0` | `case91_S_b0_A` | 4 | 0 | true | 0 | `CHBS` | `k86 t L = 0 ∧ 0 ≤ L ∧ L ≤ m86 t + 1 ∧ (L) % 2 = 0` | STRONG |
| 55 | `S/b0/r1#1` | `case91_S_b0_r1` | 4 | 4 | true | 4 | `CHBS` | `k86 t L = 0 ∧ 1 * t - 1 ≤ L ∧ L ≤ m86 t + 1 + 1 * t ∧ (L + 1 * t) % 2 = 0` | STRONG |
| 56 | `S/b0/r2#2` | `case91_S_b0_r2` | 4 | 8 | true | 8 | `CHBS` | `k86 t L = 0 ∧ 2 * t - 1 ≤ L ∧ L ≤ m86 t + 1 + 2 * t ∧ (L + 2 * t) % 2 = 0` | STRONG |
| 57 | `S/b0/r3#3` | `case91_S_b0_r3` | 4 | 12 | true | 12 | `CHBS` | `k86 t L = 0 ∧ 3 * t - 1 ≤ L ∧ L ≤ m86 t + 1 + 3 * t ∧ (L + 3 * t) % 2 = 0` | STRONG |
| 58 | `S/b0/r4#4` | `case91_S_b0_r4` | 4 | 16 | true | 16 | `CHBS` | `k86 t L = 0 ∧ 4 * t - 1 ≤ L ∧ L ≤ m86 t + 1 + 4 * t ∧ (L + 4 * t) % 2 = 0` | STRONG |
| 59 | `S/b0/r5#5` | `case91_S_b0_r5` | 4 | 20 | true | 20 | `CHBS` | `k86 t L = 0 ∧ 5 * t - 1 ≤ L ∧ L ≤ m86 t + 1 + 5 * t ∧ (L + 5 * t) % 2 = 0` | STRONG |
| 60 | `S/b0/r6#6` | `case91_S_b0_r6` | 4 | 24 | true | 24 | `CHBS` | `k86 t L = 0 ∧ 6 * t - 1 ≤ L ∧ L ≤ m86 t + 1 + 6 * t ∧ (L + 6 * t) % 2 = 0` | STRONG |
| 61 | `S/b0/r7#7` | `case91_S_b0_r7` | 4 | 28 | true | 28 | `CHBS` | `k86 t L = 0 ∧ 7 * t - 1 ≤ L ∧ L ≤ m86 t + 1 + 7 * t ∧ (L + 7 * t) % 2 = 0` | STRONG |
| 62 | `S/b1/A#8` | `case91_S_b1_A` | 4 | 32 | true | 1 | `CHBS` | `k86 t L = 1 ∧ 0 ≤ o1 ∧ o1 ≤ m86 t + 1 ∧ (o1) % 2 = 1` | STRONG |
| 63 | `S/b1/r1#9` | `case91_S_b1_r1` | 4 | 36 | false | 5 | `CHBS` | `k86 t L = 1 ∧ t ≤ o1 ∧ o1 ≤ m86 t + 1 + 1 * t ∧ (o1 + 1 * t) % 2 = 1` | STRONG |
| 64 | `S/b1/r2#10` | `case91_S_b1_r2` | 4 | 38 | false | 7 | `CHBS` | `k86 t L = 1 ∧ 2 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 2 * t ∧ (o1 + 2 * t) % 2 = 1` | STRONG |
| 65 | `S/b1/r3#11` | `case91_S_b1_r3` | 4 | 42 | false | 11 | `CHBS` | `k86 t L = 1 ∧ 3 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 3 * t ∧ (o1 + 3 * t) % 2 = 1` | STRONG |
| 66 | `S/b1/r4#12` | `case91_S_b1_r4` | 4 | 46 | false | 15 | `CHBS` | `k86 t L = 1 ∧ 4 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 4 * t ∧ (o1 + 4 * t) % 2 = 1` | STRONG |
| 67 | `S/b1/r5#13` | `case90_S_b1_r5` | 4 | 50 | false | 19 | `CHBS` | `k86 t L = 1 ∧ 5 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 5 * t ∧ (o1 + 5 * t) % 2 = 1` | STRONG |
| 68 | `S/b1/r6#14` | `case90_S_b1_r6` | 4 | 54 | false | 23 | `CHBS` | `k86 t L = 1 ∧ 6 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 6 * t ∧ (o1 + 6 * t) % 2 = 1` | STRONG |
| 69 | `S/b1/r7#15` | `case91_S_b1_r7` | 4 | 58 | false | 27 | `CHBS` | `k86 t L = 1 ∧ 7 * t - 1 ≤ o1 ∧ o1 ≤ m86 t + 1 + 7 * t ∧ (o1 + 7 * t) % 2 = 1` | STRONG |
| 70 | `S/b2/A#16` | `case91_S_b2_A` | 4 | 62 | false | 0 | `CHBS` | `k86 t L = 2 ∧ 0 ≤ o2 ∧ o2 ≤ m86 t + 1 ∧ (o2) % 2 = 0` | STRONG |
| 71 | `S/b2/eq#17` | `case91_S_b2_eq` | 4 | 64 | false | 2 | `CHBS` | `k86 t L = 2 ∧ o2 = m86 t + 2` | STRONG |
| 72 | `S/b2/r1#18` | `case91_S_b2_r1` | 4 | 66 | false | 4 | `CHBS` | `k86 t L = 2 ∧ t ≤ o2 ∧ o2 ≤ m86 t + 1 + 1 * t ∧ (o2 + 1 * t) % 2 = 0` | STRONG |
---

## 3. Why these are inhabitants, not "a state that happens to satisfy the text"

*TIER: EVIDENCE.* Four confirmations, each by a **different code path**, all 72/72:

| # | confirmation | how it is computed | result |
|--:|:--|:--|:--|
| 1 | `clause` | the clause is re-parsed a **second time** from the same bytes (two independent `parse_pred` calls; a self-test asserts the two tables are atom-identical) and re-evaluated at `(t, L)` | 72/72 |
| 2 | `hyp` | the owning theorem's **own hypothesis atoms**, taken from its `.lean` signature (excluding `hleg` and `4 ≤ t`), evaluated at `(t, L)` | 72/72 |
| 3 | `bfs` | `(L, d)` ∈ forward closure `reach_bfs(a86 t, b86 t, H = cap86 t)` from the root `(cap86 t, East)` in `0 ≤ L ≤ H`. **This engine never reads `pred90`** | 72/72 |
| 4 | `succ` | the chosen colour's successor satisfies `pred90` **and** `phi86 t (succ) = phi86 t L + u34 heading'` — i.e. exactly the conjunction the step-closure theorem concludes | 72/72 |

Confirmation 3 is load-bearing: it says the witness is a **reachable state of the ant model**,
not merely a tuple satisfying a predicate, and it is independent because the BFS enumerates
`succPQ` successors only (`pred90` is not an input). Confirmation 2 is what makes
`CLAUSE_MATCH` meaningful: the triple satisfies the *theorem's* hypotheses, not just its
`pred90` shadow, so a theorem stronger than its clause would be caught (none is: the
clause ↔ theorem map is a bijection, self-test T6).

### 3.1 "Empty run" is decided by exact integer arithmetic, not by scanning

At fixed `t` every atom is a linear constraint in `L`: the band atom `k86 t L = k` is the
interval `[k·b, (k+1)·b − 1]` (or `[3b, ∞)`), `d ≤ 0` / `d = 0` are half-lines / points, and
a parity atom fixes `L mod 2` or nothing. So the solution set is **exactly** an interval plus
a parity, and `solve_L` returns `(lo, hi, parity)` or "unsatisfiable" in closed form
(`ceil` of a negative-denominator quotient done exactly, not by float).

It agrees with the brute-force `L`-scan — including the *smallest* solution — on **all
72 × 11 = 792 (class, t) pairs** (self-test T11). Consequences used below (*TIER: EVIDENCE*):

| notion | definition | classes affected |
|:--|:--|:--|
| *window-empty run* at `t` | no integer solution in `0 ≤ L ≤ cap86 t` | `N/b3/B`, `W/b2/A_m-1`, **only at `t = 4`** |
| *arithmetically empty* run at `t` | no integer solution at all | the same two pairs — so the `t = 4` emptiness is **not** cap truncation |

Both reproduce round-27 §3.4: `N/b3/B` at `t = 4` is forced to `o = 4` with parity
`(o + t) % 2 = 1` failing; `W/b2/A_m-1` at `t = 4` needs `o ≤ m86 4 − 1 = −1`. In both cases
the *candidate* simply moves to `t = 5` (`N/b3/B` → `L = 123`, `W/b2/A_m-1` → `L = 79`), so
neither class is degenerate — they are just one `t` later. These are the only two
`EMPTY-RUN` notes in the table.

---

## 4. Degeneracy accounting (deliverable 4) and the negative controls

*TIER: EVIDENCE.* A candidate is counted only if **none** of these flags fires; any flag
would demote it to `WEAK(...)` and remove it from `INHABITED`. *TIER: EVIDENCE.*

| flag | meaning | fired on the 72 candidates |
|:--|:--|--:|
| `OUT-OF-RANGE` | `t ∉ [4, 14]` | **0** |
| `OVER-CAP` | `L > cap86 t` (inconsistent with the cap window) | **0** |
| `NO-LEGAL-COLOUR` | neither colour's successor lies in `[0, cap86 t]` | **0** |
| `NOT-REACHABLE` | candidate not in the BFS closure (would contradict pred90 exactness) | **0** |
| `CLAUSE-FAIL` / `HYP-FAIL` / `SUCC-FAIL` / `NO-THEOREM` | a confirmation failing / clause owned by no `case*` theorem | **0** |
| `EMPTY-RUN` (as a flag) | candidate's own `t` arithmetically empty | **0** (reported as a *note* on the two classes above, not as a flag) |

So **`WEAK = 0`, `DEAD = 0`** — and that is a *measured* zero, not a default: every flag is
exercised by a negative control inside the self-test suite (T12), so a broken flagger would
show up as a failing assertion rather than as a silent all-clear (*TIER: EVIDENCE*):

| negative control | expectation | caught? |
|:--|:--|:--|
| corrupt **any single atom** of **any** clause (negate it exactly: `k=n → k=n+1`, `d≤0 → 1−d≤0`, `d=0 → d−1=0`, parity flip) — **284 atoms over 72 clauses** | that atom flips, no other atom moves, the clause stops firing | **284/284** |
| `t = 15` and `t = 3` on a valid `L` | `OUT-OF-RANGE` | yes |
| `L = cap86 t + 1` | `OVER-CAP` | yes |
| `N/b3/B` restricted to `t = 4` | no candidate (empty run) → forces `t = 5` | yes |
| a class's atoms evaluated on another class's candidate state | fails | yes |
| `E/b2/r1`'s top member at `t = 4` (`L = 67`) | exactly one legal colour; **black** successor `98 > cap 97` | yes |

The last row is the only place where `hleg` is not decorative: that member is legitimately in
the class but loses its black branch to the cap. It is the same phenomenon round-27 §3.3
recorded (`case91_E_b2_r1`: `pop = 41`, `inst = 71`).

---

## 5. Diffs against round 27 (deliverable 5)

### 5.1 `pred90` as parsed today vs round 27 — **IDENTICAL** (and why that is provable)

*TIER: EVIDENCE.*

| check | result |
|:--|:--|
| round-27's own parser (`scripts/fam17_classes_round27.py`, imported read-only, md5 `4704afbd…` = the md5 round-27 published) re-run on **today's bytes** | clause table **atom-identical** to this lane's parse |
| per-direction clause counts today vs round 27 | `17 / 19 / 17 / 19` = **72** vs `17 / 19 / 17 / 19` |
| `def pred90` block bytes (the carrier `CaseI90SeventeenthFamilyExtend.lean`) | **8 614 bytes, md5 `83b231d5a2d694541a623ebdd2d19d47`** |
| carrier file | 984 lines, md5 `e784eed1c730c6604c34558ba8ac1fe1`, **mtime 01:08:09** |

Timeline (mtimes, sorted): `CaseI86` 00:07:28 → **`CaseI90` 01:08:09** → *round-27 script
03:02:25* → *round-27 report 03:02:43* → **tail 03:29:39** → **head 03:34:59**.

So the bytes `pred90` lives in have **not been touched since two hours before** round-27 took
its measurement, and round-27's parser reproduces this lane's table on today's bytes anyway.
Two honest caveats: `scratch-codex/` is **untracked in git**, so there is no blob to diff
against — the evidence is mtime + hash + re-parse, not a VCS record; and a hostile editor
could in principle preserve an mtime, which is why the *re-parse* (not the timestamp) is the
verdict-bearing evidence.

**Round-27's "`pred90` is exact" verdict is therefore re-validated on today's bytes**:
this lane re-derives it independently — `pred90` declares **no** state the BFS does not reach,
and covers **every** reachable state, on all 11 `t` (self-test T10; 3 156 reachable states).

### 5.2 The head module changed after round-27's measurement — **read this**

*TIER: EVIDENCE.* This is a real discrepancy, not a style note.

| fact | round-27 measurement | today |
|:--|:--|:--|
| `CaseI91SeventeenthFamilyClasses.lean` | **2 883 lines, 71 theorems** (md5 prefix `0b34fae7`, recorded by the module's own leftover `.summary` at 02:49:57) | **2 352 lines, 60 theorems** (49 `case91_*` + 11 helpers), md5 `9a347010…`, mtime **03:34:59** |
| `CaseI91bSeventeenthFamilyClassesTail.lean` | did not exist at round-27's run | **551 lines, 11 theorems** (all `case91_*`), md5 `2ed100ba…`, mtime **03:29:39** |
| round-27 self-test **T9** `len(scan_theorems(head)) == 71` | PASS | **FAIL — 60 ≠ 71** (reproduced; round-27's script now aborts in `self_test`) |
| 60 `case91_*` total | in one file | split 49 + 11, **same 60 names** (`S/b0_r6` … `S/b2_r1` moved to the tail) |
| theorem → class-label map | — | **0 changes**; 0 theorems vanished; 0 new |

What survives and what does not:

* **Survives:** all 72 classes, all 72 clause labels, all **792 published per-t reachable-member
  counts** (re-derived from BFS: **0 mismatches**), the `pred90` parse, and therefore every
  reachability verdict of round 27.
* **Does not survive:** any citation of the form "`CaseI91SeventeenthFamilyClasses.lean`
  declares 71 theorems" or "the head alone closes all 60 classes". The head alone closes 49;
  the last 11 live in the tail, which `import`s the head. The **union** is still 60, and
  `60 + 12 = 72`.
* The split is consistent with the stated motive (per-module `-M1536` kernel gate). The two
  gate logs on disk now list **60** (head) and **11** (tail) `#print axioms` lines, each
  `[propext, Classical.choice, Quot.sound]`. *That is a log claim, not this lane's
  verification* — this lane never runs Lean; it is mentioned only so no future lane mistakes
  "EVIDENCE-tier witness" for "kernel-checked existence".

### 5.3 Per-class verdict diff

*TIER: EVIDENCE.* `research/F8_ROUND27.md` §2.2 was parsed as text (not retyped) and compared
with this lane's BFS census, per class and per `t` (*TIER: EVIDENCE*):

| diff | count |
|:--|--:|
| published per-`t` counts compared / mismatched | **792 / 0** |
| classes whose verdict word changed (`reachable every t` / `reachable k/11 t`) | **0** |
| classes present in round 27 but absent today | **0** |
| `§3.1`/`§3.2` theorems whose class label changed / vanished / appeared | **0 / 0 / 0** |

The two classes round 27 reported as "reachable 10/11 t (empty at `t = 4`)" are exactly the
two this lane moves to `t = 5` — an independent confirmation of that arithmetic. Nothing was
"corrected" here: round-27's class-level census holds up completely.

---

## 6. Self-tests (deliverable 6)

*TIER: EVIDENCE.* **`SELFTEST_PASS = 83/83`**, run before any table is printed; a failure
raises and no table appears (`T12` contains the negative controls of §4).

| group | content |
|:--|:--|
| T1–T2 (16) | `turn` black-left/white-right; `LEFT`/`RIGHT` inverse; `succPQ` on 4 headings × 2 colours × 4 `t`; `a86/b86/cap86` regex-matched against the source; `m86` even, `0 ≤ m86 t ≤ t−3`; `k86` cuts `8t−2/16t−3/24t−4`; `phi86 t (cap86 t) = (0,0)` |
| T3–T4 (9) | linear-form parser; `pred90` counts `17/19/17/19 = 72`; **agreement with round-27's parser** |
| T5–T6 (5) | head = 60 theorems (49+11) **≠ round-27's 71**; tail = 11; `60+12 = 72`; 72 clauses ↔ 72 theorems bijection |
| T7–T8 (9) | the four confirmations on all 72; inside `t=4..14`, `0 ≤ L ≤ cap86 t`; candidate == brute-forced `min` of valid triples; colour minimal |
| T9–T11 (10) | cap reproduced by independent linear scan; `pred90` exactness (0 over-declared, 3 156 states covered); the two `t = 4` empty runs (window *and* arithmetic); exact solver == `L`-scan on **792/792** |
| T12–T13 (12) | negative controls: `284/284` single-atom corruptions caught, `t = 15`, `t = 3`, `L = cap+1`, empty run, cross-class, illegal colour; AST read-only audit |

---

## 7. Reproduce

```bash
cd /root/langtonsant
python3 scripts/fam17_witness_census_round28.py              # full report (1.3–2.0 s)
python3 scripts/fam17_witness_census_round28.py --quiet      # aggregates + diffs only
python3 scripts/fam17_witness_census_round28.py --readonly-check
python3 scripts/fam17_witness_census_round28.py --selftest-only
python3 scripts/fam17_witness_census_round28.py --repro
```

Files read: the four fam17 `.lean` files, `research/F8_ROUND27.md`,
`scripts/fam17_classes_round27.py` (imported read-only, no `.pyc` written), plus the leftover
`CaseI91…summary` if present. Nothing else is touched.

---

## 8. What this does NOT establish

Plainly, so no future lane can quote it out of context:

* **An evidence-tier inhabitant is not a kernel `∃`.** This census does **not** prove
  `∃ t L c, pred90 t L .east ∧ …`, and it does not prove *any* Lean proposition. There is still
  **no** witness/non-vacuity theorem in `CaseI90`, `CaseI91` or its tail. If a downstream
  assembly needs inhabitation **inside the kernel**, somebody must write the `∃` and its term
  (`⟨4, 35, false, by decide/omega…⟩`); this report only tells them which triple to write,
  and that the triple is right by external computation.
* It does not verify the Lean proofs of the 72 `case*` theorems: it re-derives their
  *statements'* semantics on one witness each, it never typechecks them. The head/tail gate
  logs assert `#print axioms ⊆ {propext, Classical.choice, Quot.sound}` — a log claim.
* It proves nothing for `t > 14`, and nothing for `t < 4` (not part of the family's domain).
* It does not prove `cap86` is a supremum (only: potential exists at `H = cap86 t`, fails at
  `H + 1`, `t = 4..14`). It does not "fix" round 27. It **confirms** round-27's class-level census (0/792 mismatches)
  while **invalidating one of its file-level premises** (§5.2). Round-27's script now fails its
  own T9 on today's tree; that is a stale assertion about a file, not a mathematical error.
* The 72 witnesses are the *lexicographically smallest* ones, not canonical or geometrically
  minimal. `t = 4` is a small-`t` convenience — 70/72 classes inhabit there because that is
  where the search starts, **not** because the classes only occur there.

---

## 9. Verdict (verbatim from the run)

```
== VERDICT ==
   every class has an explicit candidate triple               PASS
   INHABITED = 72/72 (no WEAK, no DEAD)                       PASS
   CLAUSE_MATCH = 72/72                                       PASS
   every candidate is BFS-reachable                           PASS
   every candidate's successor satisfies pred90 and advances phi86 PASS
   measured cap == cap86 t on t = 4..14                       PASS
   pred90 parse today == round-27 parse (or round-27 not importable) PASS
   round-27 per-class counts/verdicts unchanged               PASS
   round-27 theorem->class mapping unchanged                  PASS

   F9-28: SELFTEST_PASS=83/83  INHABITED=72/72  CLAUSE_MATCH=72/72
   family-17 head=60 theorems (49 case91), tail=11 (all case91), CaseI90 case90_*=12
   TIER: EVIDENCE -- external exhaustive computation, not a theorem;
   an inhabitant here is NOT a kernel `∃` and must not be cited as one;
   nothing here enters the Lean trust base; t > 14 stays open.
   VERDICT=pass
```

Three numbers to carry forward: **`INHABITED = 72/72`**, **`CLAUSE_MATCH = 72/72`**,
**`SELFTEST_PASS = 83/83`** — plus the one **loud** caveat: the head module is now
**60 theorems, not 71**, and `CaseI91b…Tail.lean` holds the other 11.
