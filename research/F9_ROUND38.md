# Round 38 / lane F9 — independent prediction numbers: `|cutFree 8 L|` at `L = 13, 14` (two disjoint routes), the `176` deficit listed word by word, the Front-C corridor at `N = 10, 11, 12`, and family 18's `m95` / band-1 prefix table

**TIER: EVIDENCE — external exact computation, not a theorem.**

Nothing below is a Lean theorem, nothing entered the trust base, and **no
`.lean` file was written, compiled, modified, imported or invoked** by this lane:
no `lake build`, no `#print axioms`, no `.olean` opened or read, no
`SingleBlackEarly` / `SingleBlackFull` touched. Every Lean input is opened as
**text only** (`open(..., "r")`) and parsed. This lane owns exactly two files:

* `scripts/fam_census_round38.py`
* `research/F9_ROUND38.md` (this note)

`fam_census_round3[0-7].py` were **not** modified, **not** imported and **not**
copied. The two `|cutFree|` routes below share **no code with each other**:
route A is a word-by-word evaluation of the four literal `MatchAt` equations,
route B is a **column dynamic program** that never enumerates a word and never
calls `MatchAt`. A third, closed-form route (inclusion–exclusion over the live
widths, nested binomials) is used as an arithmetic arbiter for `L = 13, 14`.

```
cd /root/langtonsant
python3 scripts/fam_census_round38.py --all        # full report + controls
python3 scripts/fam_census_round38.py --selftest   # controls only
python3 scripts/fam_census_round38.py --quiet      # verdicts only
python3 scripts/fam_census_round38.py              # summary
```

Observed:

```
SELFTEST_PASS=64/64            (positive 44/44, negative controls 20/20)
SEMANTICS/CUTFREE_AB/CUTFREE_AC/A310_GATED/PREDICT_13_14/DEFICIT/
FRONTC_CORRIDOR/FAM18_CLAUSES : MATCH (8/8 axes)
DISAGREEMENT_COUNT=0
TIER: EVIDENCE.  Nothing here enters the Lean trust base.
```

Two consecutive `--all` runs and two consecutive `--selftest` runs are
**byte-identical** (`cmp` clean; §6).

---

## 0. Answers in one screen

| # | question | measured answer | status |
| :-- | :--- | :--- | :--- |
| 1 | route A — does it implement the source semantics? | 18/18 source-text patterns re-checked (`cnt`, `ones`, `sgn`, `Width`, `MatchAt` ×5, `pref` ×2, `prefBlock`, `CutFreeBelow` ×3, `a296_evOd`, `a296_toBlock`, `a296_cutFreeBelowDec`) | EXACT |
| 1 | route B — what is it? | DP over column states `(a,b)` = black counts of the two half-prefixes; a transition landing on `a = b = c/2` for even `c < n` is killed; **no word is ever enumerated** | EXACT |
| 1 | do they agree? | **yes**, `n ∈ {5,8}`, `L = 0..14`, table **and** every entry | MATCH |
| 1 | `\|cutFree 8 L\|`, `L = 0..14` | `1, 2, 4, 8, 12, 24, 48, 96, 172, 344, 688, 1376, 2576,` **`5152, 10304`** | MATCH (≤ 12), PREDICTED (13, 14) |
| 1 | A310's gated numerals (parsed from its source) | `L=8: 172`, `L=9: 344`, `L=10: 688`, `L=11: 1376`, `L=12: 2576` — all reproduced | MATCH |
| 1 | **`L = 13` prediction** | **`5152`** (A, B and C all give `5152`) | PREDICTION |
| 1 | **`L = 14` prediction** | **`10304`** (A, B and C all give `10304`) | PREDICTION |
| 1 | structure | `\|cutFree 8 L\| = 161·2^(L−8)` and `\|cutFree 5 L\| = 172·2^(L−8)` for `L = 12, 13, 14`; the `n = 8` deficit is multiplicative, not a one-off | MEASURED |
| 2 | the 176 missing words at `L = 12` | listed one by one, all `12`-bit tokens (§2.3); **176 "cut by `k = 6` only", 0 "a smaller `k` also cuts"** | MEASURED |
| 2 | the 400 words that *do* match at `k = 6` | `176` exclusive `+ 80` (also `k=2`) `+ 80` (also `k=4`) `+ 64` (both) `= 400` | MEASURED |
| 2 | matched-at / exclusive counts | matched `1024 / 576 / 400`; exclusive `1024 / 320 / 176`; intersections `256 / 144 / 144 / 64` | MATCH (round 37) |
| 2 | A311's sample word `111001011000` | parsed out of A311's `#v[...]` to exactly `111001011000`; `ev = 110010` (3 blacks), `od = 101100` (3 blacks); matched at `k = 6` and at **neither** `2` nor `4` | MATCH |
| 3 | Front C, `N = 10` | realizable `1792 / 4096`; `rofL ≤ 1`: **`1544`**; `rofL = 1`: `664`; corridor: **`0`** | MEASURED |
| 3 | Front C, `N = 11` | realizable `3056 / 8192`; `rofL ≤ 1`: **`2560`**; `rofL = 1`: `1136`; corridor: **`0`** | MEASURED |
| 3 | Front C, `N = 12` | realizable `5200 / 16384`; `rofL ≤ 1`: **`4232`**; `rofL = 1`: `1976`; corridor: **`0`** | MEASURED |
| 3 | does `rofL ≤ 1 ∧ 2 ≤ revisitCount` exist at `N = 10, 11, 12`? | **no** — and no instance to exhibit. The maximum `revisitCount` over all `rofL ≤ 1` pairs is **`1`** at every `N` scanned (`9..16`), i.e. the corridor is empty *by exactly one revisit* | MEASURED |
| 3 | archive cross-check (numerals **quoted** from the round-37 read; see §3.6) | realizable(`N=9`) `= 1048 = 1048/2048` ✔ ; `rofL ≤ 1` at `N=9` `= 936` ✔ ; the `N=12` probe numeral `1976` is my **`rofL = 1`** count (my `≤ 1` is `4232`) | MATCH / LABEL NOTE |
| 4 | `m95` zero set, all of `Int` | **`{3, 4}`** (`t = 3` is a zero too — `m95 t = 0 ⟺ t = 4` is **false** over `ℤ`) | EXACT |
| 4 | `m95` zero set on `[4,200]` | **`{4}`** | EXACT |
| 4 | existing `pred95` clauses | **12** clause defs, **3 per heading**, **all band 1** (`k95 t L = 1`), runs `E/W {1,2,3}`, `N/S {2,3,4}`; every one of them has a witness for **every** `t ∈ [4,200]` (`2364/2364`), i.e. none is ever empty | MEASURED |
| 4 | complete `q = 8` clause table | **DOES NOT EXIST** in this checkout: zero clause defs for band `0`, `2` or `3` in `persist-d/`; `CaseI96` itself says the full BFS table "is TODO" and that `pred95` is band-1 only | ATTESTED |
| 4 | `FAM18_TMIN = 5` | still an **EXTRAPOLATION** — a band-1-only table cannot measure a family-wide `t` threshold | LABELLED |
| + | UNVERIFIED here | `n ∉ {5,8}`; `L > 16`; `t > 200`; `N > 16` for Front C; the *global* corridor | labelled |

**One-line verdict.** The `n = 8` column is `161·2^(L−8)` from `L = 12` on, so
the two numbers the next kernel round must arbitrate are **`L = 13 → 5152`** and
**`L = 14 → 10304`**, obtained on three code-disjoint routes; the `176` deficit
is *entirely* the width-6-exclusive set (all 176 listed, 0 co-killed — the other
`224` of the `400` width-6 matchers are already killed at width 2 or 4); the
Front-C corridor is empty at `N = 10, 11, 12` (and at `9, 13, 14, 15, 16`) with
`max revisitCount = 1` over the whole `rofL ≤ 1` set; and family 18 still has
**only** a 12-clause band-1 prefix table, so `FAM18_TMIN = 5` remains an
extrapolation.

---

## 1. Deliverable 1 — `|cutFree 8 L|` on two disjoint routes, and the `L = 13, 14` predictions

### 1.1 The semantics, read out of the source (not remembered)

Eighteen patterns in five files are re-extracted from the text and
pattern-checked, so a moved source byte is a loud `MISS` (and `--selftest`
fails), never a silent quirk:

| def | file | pattern that must occur | what it fixes |
| :-- | :--- | :--- | :--- |
| `cnt` | `A219Parity` | `\| b :: t => (if b then 1 else 0) + cnt t` | black count |
| `ones` | `A219Parity` | `(cnt r.ev : Int) + (cnt r.od : Int)` | blacks in a row |
| `sgn` | `A219Parity` | `(cnt r.od : Int) - (cnt r.ev : Int)` | `od` **minus** `ev` |
| `Width` | `A219Parity` | `(r.ev.length : Int) = M ∧ (r.od.length : Int) = M` | both halves have `M` columns |
| `MatchAt` | `A219Parity` | the four equations `B0.ones = M + B3.sgn`, `B1.ones = M + B2.sgn`, `B2.ones = M - B0.sgn`, `B3.ones = M - B1.sgn`, plus `Width M B0` | the four linear equations |
| `pref` | `A234AllEightN8Survivors` | `r.ev.take k`, `r.od.take k` | prefix = **take** |
| `prefBlock` | `A243ArbitraryEvenTowerFamilies` | `(A234.pref B.1 k, A234.pref B.2.1 k, A234.pref B.2.2.1 k, A234.pref B.2.2.2 k)` | component order `0,1,2,3` |
| `CutFreeBelow` | `A295CutFreenessWidthStructure` | `1 ≤ k`, `k < n`, `(prefBlock B k).2.2.2` | `k = 1 .. n−1`, four rows in order |
| `a296_evOd` | `A296CutFreeSurvivorType` | `b0 :: ev, b1 :: od` | `ev = c₀c₂c₄…`, `od = c₁c₃c₅…` |
| `a296_toBlock` | `A296CutFreeSurvivorType` | `(r, r, r, r)` | four **identical** rows |
| `a296_cutFreeBelowDec` | `A296CutFreeSurvivorType` | `(List.range n).all` | the same `k`-range, decided |

### 1.2 Route A — the literal `MatchAt` route

Build `r = (ev, od)` from the word, keep **four distinct row copies** (as
`a296_toBlock` does), prefix all four with `take`, test `Width k`, then evaluate
all four linear equations with exact integer arithmetic. Odd widths can never
satisfy them (`2·cnt = k` has no integer solution), which the run measures
rather than assumes.

### 1.3 Route B — the column DP (no enumeration, no `MatchAt`)

For the uniform transport `(r,r,r,r)` the four `MatchAt` equations collapse to
`2·cnt(ev[:k]) = k` and `2·cnt(od[:k]) = k` with `Width k`. That makes the
width-`k` match a function of the prefix black counts alone, so the count of
cut-free words is a **path count**: process columns `c = 1..⌊L/2⌋`, each column
contributing one `ev` bit and one `od` bit; state = `(a,b)` = black counts so far;
a transition into `a = b = c/2` with `c` even and `c < n` is the first matched
width, so it is dropped (killed words stay killed). For odd `L` the trailing
even-index bit is unconstrained (`2^(L−2⌊L/2⌋)`).

Route B never builds a word and never calls `MatchAt`; its agreement with route
A therefore tests the *criterion*, not the loop. It is also cheap, so it is run
two lengths further than route A (`L ≤ 16`).

### 1.4 Route C — inclusion–exclusion with nested binomials

`A_S(L) = Π_{half ∈ {⌈L/2⌉, ⌊L/2⌋}} [ Π_{j} C(k_j − k_{j−1}, k_j/2 − k_{j−1}/2) · 2^(half − max k) ]`
for a set `S` of widths, and `|cutFree| = 2^L − Σ_{∅≠S} (−1)^{|S|+1} A_S(L)`.
No enumeration at all — this is the arithmetic arbiter for `L = 13, 14`.

### 1.5 The tables

```
L                      0   1   2   3   4   5   6   7    8    9   10    11    12    13     14
n=5  A MatchAt         1   2   4   8  12  24  48  96  172  344  688  1376  2752  5504  11008
n=5  B columnDP        1   2   4   8  12  24  48  96  172  344  688  1376  2752  5504  11008   (to L=16: 22016, 44032)
n=5  C incl-excl       1   2   4   8  12  24  48  96  172  344  688  1376  2752  5504  11008
n=8  A MatchAt         1   2   4   8  12  24  48  96  172  344  688  1376  2576  5152  10304
n=8  B columnDP        1   2   4   8  12  24  48  96  172  344  688  1376  2576  5152  10304   (to L=16: 20608, 41216)
n=8  C incl-excl       1   2   4   8  12  24  48  96  172  344  688  1376  2576  5152  10304
```

```
n = 8 and n = 5 identical for L <= 11 ; differ at L = 12: 2576 vs 2752
A310 gated numerals parsed from its source: (8,172) (9,344) (10,688) (11,1376) (12,2576)
PREDICTED  |cutFree 8 13| = 5152     |cutFree 8 14| = 10304
|cutFree 8 L| = 161*2^(L-8) for L = 12,13,14 : True   (n=5: 172*2^(L-8))
```

**Cost.** Route A enumerated `2^0 + … + 2^14 = 32767` words per `n`; `L = 14`
alone is `16384` words. The brief allows one route at `L = 14`; the second and
third routes cost nothing extra (DP state space `≤ (7·7)` per length, and the
binomials are seven products), so all three are reported. `L > 16` is
**UNVERIFIED** here (route A would be `65536+` words per `n`, route B would
still be free — but nothing beyond 16 is commissioned or claimed).

**Why `161`.** `2576 = 161·16`, `5152 = 161·32`, `10304 = 161·64`, while the
`n = 5` column is `172·16 / 172·32 / 172·64`. The deficit `2752 − 2576 = 176 =
11·16` is therefore carried multiplicatively forever, once `L ≥ 12`: every extra
bit doubles both columns and the gap. That is the structural content of "the
width-6 arm first bites at `L = 12`".

---

## 2. Deliverable 2 — the `176` at `L = 12`, word by word

### 2.1 The count table

```
|cutFree 5 12| = 2752 ; |cutFree 8 12| = 2576 ; difference = 176
matched-at      k=2: 1024   k=4: 576   k=6: 400
intersections   {2,4}: 256  {2,6}: 144  {4,6}: 144  {2,4,6}: 64
exclusive       k=2: 1024   k=4: 320   k=6: 176        (sum 1520 = union)
```

Classification of the **176 missing words** (in `cutFree 5 12`, not in
`cutFree 8 12`):

| class | count |
| :--- | --: |
| only cut by `k = 6` (no smaller `k` cuts) | **176** |
| a smaller `k` also cuts | **0** |
| total | 176 |

Classification of the **400 words that do match at `k = 6`** — this is where the
classification is informative, because a word can match at 6 *and* at a smaller
width:

| class | count |
| :--- | --: |
| cut by `k = 6` only (= the deficit) | **176** |
| also cut by `k = 2` only | 80 |
| also cut by `k = 4` only | 80 |
| also cut by both `k = 2` and `k = 4` | 64 |
| total matched at `k = 6` | 400 |

So the deficit has **exactly one contributor** and **no interaction term**: the
`176` is the width-6-exclusive set, and the `224 = 80 + 80 + 64 = 144 + 144 − 64`
co-killed words are *not* part of it. `176` is reproduced three ways: by
enumeration (route A), by the binomial closed form
`400 − (144 + 144 − 64) = 176`, and by the table difference `2752 − 2576`.

### 2.2 A311's sample word, re-derived

A311's `a311_k6_witness` is parsed out of the `#v[true, true, …]` literal and
re-rendered as bits: **`111001011000`** — exactly the word the brief names.
Then, from the semantics (§1.1): `ev = 110010` (3 blacks), `od = 101100`
(3 blacks); `k = 2`: `cnt(ev[:2]) = 2 ≠ 1` → no match; `k = 4`:
`cnt(ev[:4]) = 2 = 4/2` ✔ but `cnt(od[:4]) = 3 ≠ 2` → no match; `k = 6`:
`3 = 3 = 6/2` ✔✔ → **matched at `k = 6` only**, hence in `cutFree 5 12` and not
in `cutFree 8 12`. A311's other three closed witnesses behave as it claims:
`110000000000` at `k=2` only, `111100000000` at `k=4` only, and the all-white
word at no live width.

### 2.3 The 176 words, listed (4 per line; the full list is also printed by `--all`)

```
    111111000000  111101100000  110111100000  011111100000
    111110010000  111011010000  101111010000  111100110000
    110110110000  011110110000  111001110000  101101110000
    111101001000  110111001000  011111001000  110101101000
    011101101000  010111101000  111100011000  110110011000
    011110011000  111001011000  101101011000  110100111000
    011100111000  010110111000  010011111000  000111111000
    111110000100  111011000100  101111000100  111100100100
    110110100100  011110100100  111001100100  101101100100
    111010010100  101110010100  101011010100  111000110100
    101100110100  101001110100  100011110100  001011110100
    111101000010  110111000010  011111000010  110101100010
    011101100010  010111100010  111100010010  110110010010
    011110010010  111001010010  101101010010  110100110010
    011100110010  010110110010  010011110010  000111110010
    110101001010  011101001010  010111001010  010101101010
    110100011010  011100011010  010110011010  010011011010
    000111011010  010100111010  010001111010  000101111010
    110100001110  011100001110  010110001110  010011001110
    000111001110  010100101110  010001101110  000101101110
    010010011110  000110011110  100001011110  001001011110
    000011011110  010000111110  000100111110  000001111110
    111110000001  111011000001  101111000001  111100100001
    110110100001  011110100001  111001100001  101101100001
    111010010001  101110010001  101011010001  111000110001
    101100110001  101001110001  100011110001  001011110001
    111010000101  101110000101  101011000101  111000100101
    101100100101  101001100101  100011100101  001011100101
    101010010101  101000110101  100010110101  001010110101
    111000001101  101100001101  101001001101  100011001101
    001011001101  010010101101  000110101101  100001101101
    001001101101  000011101101  101000011101  100010011101
    001010011101  100000111101  001000111101  000010111101
    110100001011  011100001011  010110001011  010011001011
    000111001011  010100101011  010001101011  000101101011
    010010011011  000110011011  100001011011  001001011011
    000011011011  010000111011  000100111011  000001111011
    111000000111  101100000111  101001000111  100011000111
    001011000111  010010100111  000110100111  100001100111
    001001100111  000011100111  101000010111  100010010111
    001010010111  100000110111  001000110111  000010110111
    010010001111  000110001111  100001001111  001001001111
    000011001111  010000101111  000100101111  000001101111
    100000011111  001000011111  000010011111  000000111111
```

Every token is `12` bits, all `176` are distinct, and each one is *matched at
`k = 6` and at neither `k = 2` nor `k = 4`* — that is the classification of §2.1,
measured word by word rather than inferred from the arithmetic.

---

## 3. Deliverable 3 — the Front-C corridor at `N = 10, 11, 12`

### 3.1 What is implemented, and the assumptions written down

`LangtonsAnt.lean`'s `turn`, `Direction.left`, `Direction.right` and `move` are
**parsed out of the source text** (`if black then d.left else d.right`; the four
`south/east/north/west` arms), and the trajectory is then implemented here from
those tables — no Lean import, no `.olean`, no `#eval`.

Assumptions, exactly as in `Round147`, and measured where they matter:

* `E` = the first-occurrence count of the arcs `ps[t] → ps[t+1]` over `t < N`;
* `V` = the number of **distinct positions** over `t = 0..N`;
* `r = rofL = E + 1 − V` in `Nat` (**truncated** subtraction) — measured
  `E + 1 ≥ V` for **every** enumerated pair, so no truncation ever fires;
* `revisitCount = N − E`;
* `realizableL` implemented **including** its `if`/`all` structure: for a pair
  `(t', t)` with `ps[t'] = ps[t]`, the colour must flip **only if** there is no
  intervening visit to that cell — i.e. consecutive visits alternate colour.
  Both the "drop the filter" and a non-geometric "always turn left" mutant are
  negative controls (§7, N15/N16).
* `Directed = undirected` **measured, not assumed**: a reversed retrace of an
  earlier arc never happens in any enumerated word,
  `reversed_retraces = 0` for every pair at every `N`, so the brief's
  "`E` = distinct *undirected* arcs" agrees with the `E` I compute.

### 3.2 The counts

```
N   pairs    realizable  rof<=1  rof=1  corridor  max revisit over rof<=1
 9     2048        1048     936    392         0            1
10     4096        1792    1544    664         0            1
11     8192        3056    2560   1136         0            1
12    16384        5200    4232   1976         0            1
13    32768        8744    6936   3320         0            1
14    65536       14720   11376   5584         0            1
15   131072       24768   18640   9360         0            1
16   262144       41648   30392  15656         0            1
```

`pairs = 4·2^N` (four directions × every colour sequence; enumeration order =
`itertools.product((False, True), repeat=N)`, direction order
`north, east, south, west` as declared in the source).

**The commissioned numbers (N = 10, 11, 12):**

* `rofL ≤ 1` on realizable pairs: **`1544`, `2560`, `4232`**;
* `rofL = 1` (the "rank-1 pin"): `664`, `1136`, `1976`;
* `rofL ≤ 1 ∧ 2 ≤ revisitCount`: **`0`, `0`, `0`** — **no instance exists, so
  there is nothing to exhibit**.

Rank histograms, for the record:

```
N= 9: r=0: 544, r=1: 392, r=2: 112
N=10: r=0: 880, r=1: 664, r=2: 248
N=11: r=0:1424, r=1:1136, r=2: 464, r=3:  32
N=12: r=0:2256, r=1:1976, r=2: 824, r=3: 144
N=13: r=0:3616, r=1:3320, r=2:1504, r=3: 304
N=14: r=0:5792, r=1:5584, r=2:2672, r=3: 672
N=15: r=0:9280, r=1:9360, r=2:4768, r=3:1280, r=4: 80
N=16: r=0:14736,r=1:15656,r=2:8496, r=3:2456, r=4:304
```

### 3.3 The sharp form of the emptiness

Over the whole `rofL ≤ 1` set the maximum `revisitCount` is **`1`** at every
scanned `N`. The corridor asks for `≥ 2`. So the emptiness is not a near miss in
the rank coordinate — it is *exactly one revisit short* in the revisit
coordinate, at every horizon scanned.

Concrete witnesses at `N = 12` (both realizable, both printed by `--all`):

| witness | `(dir, colours)` | `E` | `V` | `r` | `revisit` |
| :--- | :--- | --: | --: | --: | --: |
| rank-1 corner | `north, 000100001001` | 11 | 11 | **1** | **1** |
| rank-0 corner | `north, 000100100101` | 12 | 13 | **0** | 0 |

The first is a unicyclic walk that repeats one arc — one repeated arc short of
the corridor; the second is a tree walk with no repetition at all. Both are
useful sanity anchors for P1's `Round149`: **any** corridor inhabitant must have
`revisitCount ≥ 2`, i.e. at least two repeated arc traversals, which no
`rofL ≤ 1` pair at `N ≤ 16` has.

### 3.4 Extra (uncommissioned) windows

`N = 9` is the archive cross-check. `N = 13..16` were scanned as an extra: the
corridor stays empty there too. **This is not a claim about `N ≥ 17`**; a finite
window licenses nothing beyond itself (the same discipline `Round147` states).

### 3.5 Cost

Full scan `N = 9..16`: ~6 s wall clock, `4·(2^9+…+2^16) = 522 240` pairs, each
`O(N)` to `O(N^2)`; no memoisation, no tables on disk. This is a strict superset
of the commissioned `N = 10, 11, 12`.

### 3.6 Archive cross-check — and one labelling note

| archive numeral | archive wording (round-37 read) | my measurement |
| :--- | :--- | :--- |
| `1048/2048` (`Round147` header, `N = 9`) | "realizable" | `realizable(9) = 1048` ✔ |
| `936` (`Round147` comment, `N = 9`) | "realizable pairs with `rUsedUpTo ≤ 1`" | `rofL ≤ 1` at `N=9` `= 936` ✔ |
| `1976` (`Round147` comment, `N = 12`) | "realizable pairs with `rUsedUpTo ≤ 1`" | `rofL ≤ 1` at `N=12` is **`4232`**; **`1976` is my `rofL = 1` count** |

All three numerals are reproduced, but the third comment's predicate label is
**loose**: at `N = 12` the `≤ 1` set has `4232` members, of which `2256` have
`r = 0` and `1976` have `r = 1`. The `N = 9` comment uses `≤ 1` correctly
(`544 + 392 = 936`); the `N = 12` comment quotes the `= 1` count under the `≤ 1`
name. This is a **labelling** inconsistency, not a numeric disagreement: the
script asserts both readings explicitly (POS "archived N=12 probe numeral 1976
is the rank==1 count", NEG "rank≤1 at N=12 is not 1976"), so the distinction
cannot be lost silently. **`DISAGREEMENT_COUNT = 0`.**

**Provenance caveat (this round).** `persist-c/Round139RankOneRungNine.lean` and
`persist-c/Round147UnicyclicRankOneWindow.lean` are being **appended to by
another Front-C lane while this lane runs** (`Round147` moved from
`ca74da31ce4cbcae707c372fbccb7fec` to `77d2c5844999cdce8da9f0382ead1be4` and
grew by ~2100 lines during the round, and its header no longer contains the
`1048/2048` sentence). The three numerals are therefore carried in the script as
**quoted claims** (`ARCH_CLAIMS`) taken from the round-37 read — the script does
**not** re-parse those two moving files, because a comment parse there would make
this lane's output depend on another lane's edits. My side of every comparison is
computed from scratch (§3.1) and printed alongside.

## 4. Deliverable 4 — family 18: `m95`, and the clauses that actually exist

### 4.1 Parameters, parsed

`CaseI95EighteenthFamilyPrefix.lean` (md5 `9534d5db…`, 892 lines) parses to

```
a95 t = 10 * t - 1      b95 t = 9 * t - 1
m95 t = 2 * ((t - 1) / 2) - 2        cap95 t = 28 * t - 3 + m95 t
k95 t L = 0 for L <= 9t-2 ; 1 for L <= 18t-3 ; 2 for L <= 27t-4 ; else 3
```

(`m95` is `Int` division, i.e. **floor**: `lean_div(-3, 2) = -2`.)

### 4.2 `m95`'s zero set — both versions

Split by parity: for `t = 2q`, `m95 = 2(q−1) − 2 = 2q − 4 = 0` gives `q = 2`,
i.e. `t = 4`; for `t = 2q+1`, `m95 = 2q − 2 = 0` gives `q = 1`, i.e. `t = 3`.
Hence

```
{ t : m95 t = 0 } over ALL of Int   = {3, 4}      (scanned -400..400, plus the parity split)
{ t : m95 t = 0 } over [4, 200]     = {4}         m95 4 = 0, m95 5 = 2
```

So `m95 t = 0 ⟺ t = 4` is **false** over `ℤ` (`t = 3` is also a zero) — which is
exactly why every family-18 lemma carries `4 ≤ t`, and why that hypothesis is
**load-bearing**. This reproduces the round-31/37 measurement and the caution in
`PREPRINT_V11_DELTA_V4`.

### 4.3 The clauses that exist: 12, all band 1

```
clause defs parsed: 12 ; bands covered: [1] ; per heading: E:3  N:3  W:3  S:3
clauseE_b1_r1  E band 1 run 1 : t   ≤ L - (9t-1)  AND  L - (9t-1) ≤ m95 t + 1 + 1t
clauseE_b1_r2  E band 1 run 2 : 2t  ≤ L - (9t-1)  AND  L - (9t-1) ≤ m95 t + 1 + 2t
clauseE_b1_r3  E band 1 run 3 : 3t  ≤ L - (9t-1)  AND  L - (9t-1) ≤ m95 t + 1 + 3t
clauseW_b1_r1/2/3 : same three windows, heading west
clauseN_b1_r2/3/4 : runs 2,3,4      heading north
clauseS_b1_r2/3/4 : runs 2,3,4      heading south
```

* The four `*Clauses95` list bodies parse to exactly these names in this order
  (`list bodies == defs: True`), so the clause lists are not a second, divergent
  table.
* Every clause's band conjunct is `k95 t L = 1`. There is **no** clause def for
  band `0`, `2` or `3` anywhere in `scratch-codex/persist-d/` (the only
  `k95 t L = 0/2/3` occurrences in the directory are the band-reduction lemmas
  `k95_r0/r2/r3`, not clause predicates). `pred95` is a disjunction over these
  12 band-1 lists.
* **None of the 12 is ever empty** on the family domain: for every
  `t ∈ [4, 200]` the offset `o = j·t` satisfies both cuts (because the upper cut
  is `o ≤ m95 t + 1 + j·t`, i.e. it only needs `m95 t ≥ −1`, and `m95 (4) = 0`),
  so `L = b95 t + j·t` is a witness. Measured `2364/2364` (`12 × 197`), and
  `o = j·t` is the clause's own *minimal* offset because its lower cut is
  `o ≥ j·t`. The "mutant `m95 − 3`" control empties all 12 at `t = 4`, which is
  how the script shows that `m95 (4) = 0` is what keeps them alive.

### 4.4 Status: `FAM18_TMIN` stays an EXTRAPOLATION

A **complete `q = 8` clause table does not exist** in this checkout. `CaseI95`'s
own header says it provides "the reachable-state predicate `pred95` over a
documented PREFIX table", "this is COUNTING, NOT completeness", "the full
BFS-verified successor table (for q = 8) … [is] still OPEN"; `CaseI96` adds the
structural reason (`pred95` is band-1 only; a legal step out of band 1 lands in
band 0 or 2, so `caseI95_step_open` is not merely unproved).

Consequently **`FAM18_TMIN = 5` is an EXTRAPOLATION**: it is a statement about a
table that is not in the repository. A band-1-only table cannot measure a
family-wide `t` threshold — and at `t = 4` (where `m95 = 0`) all twelve
published clauses are *inhabited*, so nothing in the published text witnesses
`t = 5`. I do not upgrade it, and this lane adds no clause to any family ledger.

---

## 5. What this does **NOT** claim (mandatory)

* **Not a theorem.** Everything here is external exact computation. Nothing was
  compiled, proved, or checked by any kernel.
* **No `.lean` was written / compiled / imported / modified; no `.olean` was
  read or opened.** Lean files are parsed as **text** only.
* **`L = 13` (`5152`) and `L = 14` (`10304`) are PREDICTIONS, not theorems.**
  They are unverified by Lean and are offered *as the arbitration target* for
  the next kernel round. If the kernel disagrees, the disagreement is real and
  must be resolved before either number is quoted as a count.
* **`cap86 = 25t − 3 + m86` is BFS-DERIVED EVIDENCE, not a theorem.** It is not
  re-derived here; it is only named, so nothing in this note can upgrade it.
* **`t > 200` is UNVERIFIED here.** Every family-18 statement is measured on
  `4 ≤ t ≤ 200`; the clause non-emptiness claim is "for every `t` in that
  range", not for all `t`.
* **Nothing here enters the Lean trust base.** Not as a theorem, not as a
  hypothesis, not as a checked numeral.
* **The `cutFree` column is about the transport, not the ant.**
  `a296_toBlock w = (r,r,r,r)` (four *identical* rows) is what collapses
  `MatchAt` to `2·cnt(ev) = 2·cnt(od) = k`; nothing here derives that shape from
  a trajectory, so `2576 / 5152 / 10304` count words under that modelling
  choice. If the realisable row blocks are not uniform, these are counts of the
  wrong object (same caveat as round 37).
* **Front C:** the emptiness is a **finite-window** statement at
  `N = 9..16`. It says nothing about `N ≥ 17`, nothing global, nothing
  asymptotic. The corridor `rUsedUpTo = 1 ∧ 2 ≤ revisitCount ∧ 10 ≤ N` remains
  **open**; `Round147`'s `r147_corridor_global_open` stays an unasserted `Prop`.
* **`FAM18_TMIN = 5` is not a result of this lane.** It is an extrapolation from
  a table that does not exist here (§4.4). Family 18 and family 19 remain
  unproved and are not in any family ledger.
* **The two `cutFree` routes share no code, but they do share the reading of
  the `MatchAt` semantics**; that reading is printed and pattern-checked in
  §1.1 precisely so it can be audited independently of both routes.

---

## 6. Reproducibility

```
<command>: python3 scripts/fam_census_round38.py --all        <rc>: 0
<command>: python3 scripts/fam_census_round38.py --all        <rc>: 0
<md5>: 3aea5907d8a648f752c1e357c3381dec   208 lines   (both runs)
<command>: cmp run1 run2                                      <rc>: 0  -> byte-identical

<command>: python3 scripts/fam_census_round38.py --selftest   <rc>: 0
<command>: python3 scripts/fam_census_round38.py --selftest   <rc>: 0
<md5>: a67522a2f3fbbebd751236a232ce2ca1     4 lines   (both runs)
<command>: cmp run1 run2                                      <rc>: 0  -> byte-identical

<command>: python3 scripts/fam_census_round38.py --quiet      <rc>: 0
<command>: python3 scripts/fam_census_round38.py --nope       <rc>: 2  (bad CLI)
```

```
4fb777416a437ed9ab280b8230db76ac  scripts/fam_census_round38.py   (1418 lines)
```

Determinism: no clock, no randomness, no `hash()`-dependent ordering, no set
iteration in any printed order, no environment reads; all printed orders are
list or `sorted()` orders. `--all` exits `0` only when **every** axis is `MATCH`
**and** all 64 assertions pass; a failed assertion or an axis `MISMATCH` prints
`*** DISAGREEMENT ***` plus the axis detail and exits `1` (verified by injecting
a one-unit perturbation into the route-B table: two axes flipped to `MISMATCH`
and the script exited `1`).

Inputs are hashed (md5 = change detector, not authenticity):

```
LangtonsAnt.lean                                         d8967292029e5c72a93a0792b445823c    288
persist-a-width/A219Parity.lean                          f8b1045d9ad2c7a5ec6e7f2f859f7497    608
persist-a-width/A234AllEightN8Survivors.lean             c8732535e4455871739ba6e122177b49    620
persist-a-width/A243ArbitraryEvenTowerFamilies.lean      4f573fe8bbcde9314f71e78791fa0b6e    567
persist-a-width/A295CutFreenessWidthStructure.lean       021b511a6a990051ff0bd933812ce92f    340
persist-a-width/A296CutFreeSurvivorType.lean             356e00e71652c7ccdeda48055456dcdb    272
persist-a-width/A310CutFreeEightTwelveRepair.lean        75b2d32d5ce55c88509494b74597acf8    965
persist-a-width/A311CutFreeEightDeficitStructure.lean    a7b630f32e4748e1f623824cfb25b338    427
persist-d/CaseI95EighteenthFamilyPrefix.lean             9534d5dbcbf5d8a26d687ef4660c702b    892
persist-d/CaseI96Family18Assembly.lean                   700d4c0b5d7fc6f17b5e2d32fe854e15    982
```

`persist-c/Round139RankOneRungNine.lean` and
`persist-c/Round147UnicyclicRankOneWindow.lean` are **not** in this list: they
are being edited by another lane during this round, they supply only the three
*quoted* archive numerals (§3.6), and the script does not read them. Every number
above is computed from the ten files listed.

A changed input md5 means every number here must be re-measured (`A219`'s,
`A234`'s, `A243`'s, `A295`'s, `A296`'s and `CaseI95`'s md5s match the earlier
archive records — those files have not moved).

---

## 7. Self-test inventory — `SELFTEST_PASS=64/64` (44 POS, 20 NEG)

**Positive (44), grouped.**

*cutFree*: route A tables for `n = 5` and `n = 8` equal the archived heads
`1,2,4,8,12,24,48,96,172,344,688,1376,2752` / `…,2576`; route B (column DP, no
enumeration) equals route A on both `n` for `L = 0..14`; route C
(inclusion–exclusion) equals route A for `L = 0..14`; `n = 8 ≡ n = 5` up to
`L = 11` and differs at `L = 12`; A310's parsed numerals `344/688/1376/2576`
(and `L = 8 → 172`) are reproduced; `L = 13 → 5152` and `L = 14 → 10304` agree on
all three routes; the `12 → 13 → 14` doubling holds; `n = 8 = 161·2^(L−8)`;
`L = 13, 14` are *not* the `n = 5` numbers.

*Deficit*: `2752 − 2576 = 176 =` the number of listed words; all `176` are
"`k = 6` only" and `0` are co-killed; matched-at `1024/576/400`; exclusive
`1024/320/176`; `400 = 176 + 224` with `224 = 80 + 80 + 64`; A311's sample word
parses to `111001011000` and is matched at `6` only; A311's `k=2`/`k=4`
witnesses are exclusive too; the all-white word matches nothing.

*Front C*: 18 axis/consistency positives — corridor empty at the commissioned
`N = 10, 11, 12`; no first instance; `max revisit = 1` over `rofL ≤ 1` at every
scanned `N`; `E + 1 ≥ V` always; no reversed retrace; archive numerals
`1048`, `936`, `1976` reproduced against the quoted archive numerals (§3.6);
direction tables are 4-cycles; `turn` body parsed as
`if black then d.left else d.right`.

*Family 18*: params parse; 12 clauses, 3 per heading, list bodies agree; run
sets `E/W {1,2,3}`, `N/S {2,3,4}`; every clause is band 1; `m95` zeros
`{3,4}` over `ℤ` and `{4}` over `[4,200]`; `2364/2364` clause witnesses;
clause bands covered `= [1]` (so the full table is absent); `m95` always even.

**Negative (20), the ones that keep the positives honest.**

1. `|cutFree 8 12| ≠ 4096` — the criterion is not a relabelled `2^L`.
2. `|cutFree 8 12| ≠ 2752` — the `n = 5` closed form breaks at `n = 8`.
3. the `n = 8` and `n = 5` tables really differ at `L = 12`.
4. `L = 13` is not `2·|cutFree 5 12|` (`5152 ≠ 5504`) — the deficit is carried
   multiplicatively, so "double the `n = 5` value" is a wrong prediction.
5. a **mutant criterion** that keeps only the `ev` half of the `k = 2` equation
   gives a different `L = 12` count (the `od` half is load-bearing).
6. the deficit is not zero (176 words listed).
7. the co-killed count is not 176 (it is 224).
8. the deficit is not explained by widths 2 or 4 alone (`only6 > 0`).
9. `m95 t = 0 ⟺ t = 4` is **false** over `ℤ` (`t = 3` is a zero).
10. `m95 5 = 2 ≠ 0`, so `t = 5` is not in the zero set.
11. no family-18 clause asserts band `0`, `2` or `3` — the table is incomplete.
12. the corridor is not inhabited at `N = 12`.
13. `rofL ≤ 1` at `N = 12` is `4232`, **not** the archive's `1976` (which is
    `rofL = 1`) — the labelling note of §3.6, asserted.
14. a non-geometric turn rule (always left) changes the `N = 9` realizable count
    (`64 ≠ 1048`); note that swapping `left`/`right` is a grid **reflection** and
    does **not** change any count, which is why the mutant must be
    non-isometric.
15. dropping the "no intermediate visit" filter changes the `N = 9` count.
16. the `n`-window matters: the DP at `n = 6` differs from `n = 8` at `L = 14`.
17. the clause-arithmetic reader **rejects** a non-arithmetic body.
18. `clauseE_b1_r1` fails at `o = t − 1` — its lower cut is load-bearing.
19. mutant `m95 − 3` empties all 12 clauses at `t = 4` — the measured `m95 4 = 0`
    is what keeps them inhabited.
20. the A310 numeral parser has teeth: a mutated `= 2570` is not accepted as
    `2576`.

---

## 8. The numbers I most distrust

**`5152` and `10304`.** Not the arithmetic — that is three-way redundant
(`161·2^(L−8)`, the column DP, and the binomial inclusion–exclusion all agree,
and the same three routes reproduce the *gated* `2576` which a kernel has
already checked). What I distrust is that they are **predictions about an
object whose relevance is itself unproved**: they are counts of words under the
uniform transport `a296_toBlock w = (r,r,r,r)`, and the width-6 arm that creates
the whole `n = 8` column is live only because that transport makes
`MatchAt` collapse to a balance condition. If the next kernel lane's `L = 13`
census disagrees with `5152`, the first thing to check is **not** my DP but
whether its `a296_toBlock` still replicates the row four times.

**Second in line: `rofL ≤ 1 → revisitCount ≤ 1` up to `N = 16`.** The count is
mechanical and triple-anchored (1048, 936, 1976 all reproduce), but a finite
window is exactly the kind of statement that invites an over-read. It does not
say the corridor is globally empty, and the fact that the maximum revisit over
the *entire* `rofL ≤ 1` set is `1` at every horizon I scanned is suggestive, not
proof — it is the shape a counterexample at `N = 17` would have to break.

**Third: `FAM18_TMIN = 5`.** Everything I measured about it is honest (twelve
band-1 clauses, all inhabited at `t = 4`), but the honest conclusion is that the
number cannot be measured from what is in the repository. It should stay flagged
as an extrapolation until a full `q = 8` clause table exists.
