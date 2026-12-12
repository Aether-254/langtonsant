# Round 39 / lane F9 — `|cutFree 8 L|` at `L = 13, 14` on three disjoint routes, Round149's `N = 10` corridor re-derived from the Lean source, and family 18's 54-clause table (`CaseI105`) rechecked

**TIER: EVIDENCE — external exact computation, not a theorem.**

Nothing below is a Lean theorem, nothing entered the trust base, and **no `.lean`
file was written, compiled, modified, imported or invoked** by this lane: no
`lake build`, no `#print axioms`, no `.olean` opened or read, no
`SingleBlackEarly` / `SingleBlackFull` touched. Every Lean input is opened as
**text only** (`open(..., "r")`) and parsed. This lane owns exactly two files:

* `scripts/fam_census_round39.py` (2551 lines, md5 `fc2593d1f68f9802a49940b8f19e946c`)
* `research/F9_ROUND39.md` (this note)

`fam_census_round3[0-8].py` were **not** modified, **not** imported and **not**
copied (`fam_census_round38.py` is still md5 `4fb777416a437ed9ab280b8230db76ac`,
exactly the numeral round 38 printed). `research/CAMPAIGN_STATE.md` was not
touched. Scratch work stayed in `/tmp/f9r39/`.

---

## 0. Answers in one screen

| # | question | measured answer | status |
| :-- | :--- | :--- | :--- |
| 1 | `\|cutFree 8 13\|` | **`5152`** — route A (literal `MatchAt`), route B (column DP, no enumeration), route C (closed form) agree | EVIDENCE, and a **concurrently landed kernel theorem agrees** (`A314`, §2.7) |
| 1 | `\|cutFree 8 14\|` | **`10304`** — same three routes | EVIDENCE, and a **concurrently landed kernel evaluation agrees** (`A315`, §2.7) |
| 1 | control column `n = 5` | `5504` / `11008` at `L = 13 / 14`, i.e. `172·2^(L−8)` | MATCH (closed form) |
| 1 | the gated `n = 8` numerals | `172, 344, 688, 1376, 2576` at `L = 8..12` parsed out of `A310`, resp. `48, 172, 688` out of `A297` — all reproduced | MATCH |
| 1 | structure | `\|cutFree 8 L\| = 161·2^(L−8)`, `\|cutFree 5 L\| = 172·2^(L−8)` for `L = 12, 13, 14`; the `176` deficit at `L = 12` is carried multiplicatively | MEASURED |
| 2 | **R149 per-direction `rofL ≤ 1`** | **`688`**, identical for all four directions | **AGREES with R149's header** |
| 2 | **R149 `realizable ∧ rofL ≤ 1`** | **`386`** per direction (total `1544`) | **AGREES** (per-direction reading, §3.3) |
| 2 | **R149 `rofL ≤ 1 ∧ 2 ≤ revofL`** | **`152`** per direction (total `608`), all **non**-realizable | **AGREES** |
| 2 | **R149 `realizable ∧ rofL ≤ 1 ∧ 2 ≤ revofL`** | **`0`** — the corridor is empty at `N = 10` | **AGREES** |
| 2 | totals (4 × 1024 colour sequences) | realizable `1792`, `rofL ≤ 1` `2752`, `realizable ∧ rofL ≤ 1` `1544`, corridor `0` | MEASURED |
| 2 | max `revisitCount` over the **whole** `rofL ≤ 1` set | **`6`** at `N = 10` (`5, 6, 7, 8` at `N = 9..12`, i.e. `N − 4`) | MEASURED — **refutes round 38's §3.3** (§3.4) |
| 2 | max `revisitCount` over the **realizable** `rofL ≤ 1` set | **`1`** at every `N` scanned — this is what round 38 actually measured | MEASURED |
| 3 | `CaseI105` clause split | **`18` (band 0) + `36` (band 1) = `54`**, re-parsed def by def, and the heading lists `E 8 / N 10 / W 18 / S 18` are a *second* partition of the same 54 defs | MATCH |
| 3 | t = 4 and t = 5 inhabitation | **`54/54` at `t = 4`** and **`54/54` at `t = 5`**, each with an exhaustive, replayed, minimal witness `L` | MATCH (CaseI105's 54 + 54 witness lemmas) |
| 3 | Round140-style cross-clause threshold map | least `t ≥ 1` with a witness is **`1`** for 23 clauses and **`3`** for 31 clauses; **max = 3**, tight at `t = 2` (31 clauses empty), non-vacuous at `t = 3` | MEASURED |
| 3 | t ∈ [4, 200] | an explicit witness for **every** (clause, t): `10638/10638` (54 × 197), each checked by the *replayed* predicate | MEASURED |
| 3 | therefore `FAM18_TMIN = 5` | **no clause of the published table requires `t = 5`** — the table is inhabited at `t = 4` and at every `t ∈ [4,200]`; the 5 came from `m105`'s zero set, not from the table | stays an **EXTRAPOLATION** |
| 4 | controls | **`45/45` positive, `23/23` negative (`SELFTEST_PASS=68/68`)** | PASS |
| 4 | `SOURCE_REPLAY` | **`83/83` atoms** (29 core definitions + 54 family-18 clause predicates), **`59 594` comparisons** against hand-written twins | MATCH |
| — | `DISAGREEMENT_COUNT` against the commissioned targets | **`0`** | — |
| — | UNVERIFIED here | `L > 16`; `t > 200`; `t < −3` for the clause replay; `N ≥ 13` for the corridor; family-18 bands `2` and `3` (absent from the file) | labelled |

**One-line verdict.** The two numbers the next kernel round must arbitrate are
**`L = 13 → 5152`** and **`L = 14 → 10304`**, obtained on three code-disjoint
routes; **Round149's `688 / 386 / 152 / 0` reproduce exactly from a from-scratch
replay of its own definitions over all `4 × 1024 = 4096` pairs** (per direction;
the totals are `2752 / 1544 / 608 / 0`), with the corridor empty; and the
family-18 table that `CaseI105` machine-extrapolated is `18 + 36 = 54` clauses,
all inhabited at `t = 4` and `t = 5`, so it witnesses nothing about a `t = 5`
threshold — `FAM18_TMIN = 5` stays an extrapolation. Exactly one thing in the
inherited material is **wrong**, and it is in the predecessor note, not in
`Round149`: round 38's "the maximum revisit over the whole `rofL ≤ 1` set is 1"
(§3.4 below).

---

## 1. What "replay" means in this lane (and what it does not)

`scripts/fam_census_round39.py` §2 contains a **miniature Lean-4 expression
replayer**: it cuts a declaration out of the `.lean` *text*
(`decl_block`), splits off the parameter list and the body (or the `| pat => …`
arms), tokenises the body and evaluates it with exact integers, booleans, lists,
right-nested pairs and closures. Supported grammar (documented in the file so
the boundary is explicit):

* literals `0 1 …`, `true`/`false`, `[]`, `[a, b]`, `(a, b)`, `⟨a, b⟩`;
* prefix `if … then … else …`, `let pat := e` (layout-`let` lines are turned
  into explicit `;` form), `fun x => e`, `!`, `¬`, unary `-`, `decide`
  (identity on `Bool`), bare constructors (`.north`);
* infix `∨ ∧ = ≠ ≤ < ≥ > :: ++ + - * / %` with Lean's precedence, where `/` is
  `Int.ediv`/`Nat.div` and `%` is `Int.emod` for positive (literal) divisors —
  exactly Python's `//` and `%`;
* postfix `.1` / `.2`, field names (`ev`, `od`, `fst`, `snd`) and the list
  methods `length take drop getD map filter all any flatMap push countP reverse
  append`;
* pattern-matching arms on `[]`, `[b]`, `b :: t`, `b0 :: b1 :: rest`, `n + 1`,
  `0`, `.con`, `(p, q)`, variables and `_`; curried application (so `Width M B0`
  and `pdFrom (0,0) d cs` work).

**Deliberate limitation, stated once:** the replayer is untyped. `Nat`-valued
atoms are clamped at `0` on return (`nat=True`), which is exactly Lean's
truncated `Nat` subtraction *provided the subtraction is the last operation* —
true here for `rofL10`, `revofL10`, `cnt`, `ones`; and the clamp is **measured
never to fire**: a control asserts `E + 1 ≥ V` on all 4096 pairs. `∀`, `match`,
structures-by-name and resolution of typeclass notation are **not** supported,
which is why `CutFreeBelow`'s `∀ k` is pattern-checked (not replayed) and its
*decidable* form `a296_cutFreeBelowDec` is replayed instead.

Every number in this note is produced by such a replayed function, and
cross-checked against an independently hand-written twin. That is the whole
point: a moved byte in `turn`, `move`, `cnt`, `MatchAt`, `k105`, `m105` or any
family-18 clause body changes my numbers automatically.

---

## 2. Deliverable 1 — `|cutFree 8 L|` at `L = 13, 14` on three disjoint routes

### 2.1 The object

`a296_cutFreeList n L` is `(a296_allWords L).filter (a296_cutFreeBelowDec n)`,
and `A295.CutFreeBelow n B := ∀ k, 1 ≤ k → k < n → ¬ MatchAt k (prefBlock B k)…`.
For the uniform transport `a296_toBlock w = (r, r, r, r)` with
`r = ⟨w[0::2], w[1::2]⟩` (`a296_evOd`), all four rows of `prefBlock` are the
same `r_k = ⟨ev[:k], od[:k]⟩`, so with `ones = c_ev + c_od` and
`sgn = c_od − c_ev` (`c_ev = cnt(ev[:k])`, `c_od = cnt(od[:k])`) the four literal
`A219.MatchAt` equations become

```
B0.ones = k + B3.sgn  :  c_ev + c_od = k + c_od − c_ev   <=>  2·c_ev = k
B1.ones = k + B2.sgn  :  c_ev + c_od = k + c_od − c_ev   <=>  2·c_ev = k
B2.ones = k − B0.sgn  :  c_ev + c_od = k − c_od + c_ev   <=>  2·c_od = k
B3.ones = k − B1.sgn  :  c_ev + c_od = k − c_od + c_ev   <=>  2·c_od = k
```

together with `Width k` (both halves have length `k`). **That collapse is the
`A297` statement `cnt(ev[:k]) = cnt(od[:k]) = k/2`.** I do not assume it: route A
evaluates the four literal equations, route B uses only the collapsed criterion,
route C counts with the collapse; the replayed `a296_prefixMatchedDec` was also
compared with a *literal* four-equation twin on `3577` (word, k) pairs (§1), and
with the collapse predicate on `14 329` pairs during development.

`Live` widths are the even `k` with `1 ≤ k < n` and `k ≤ ⌊L/2⌋`; every odd `k`
fails `2·cnt = k` outright, and `k > ⌊L/2⌋` fails `Width k`.

### 2.2 Route A — the literal `MatchAt` route (enumeration)

For each of the `2^L` words: build `B = (r, (r, (r, r)))` (four **distinct** row
arguments, as `a296_toBlock` does), then for `k = 1 … n−1` take
`prefBlock B k`, test `Width k` and evaluate the four linear equations in exact
integers; the word is cut-free iff no `k` matches. The `k`-quantifier is the
*literal* `CutFreeBelow` range, so the width test is what excludes `k > ⌊L/2⌋`
(the run measures this rather than assuming it).
Cost: `2^0 + … + 2^14 = 32 767` words per `n`.

### 2.3 Route B — the column DP (no word is ever enumerated, `MatchAt` never called)

Process columns `c = 1 … ⌊L/2⌋`; column `c` contributes one `ev` bit and one `od`
bit; state `(a, b)` = black counts so far; a transition landing on
`a = b = c/2` with `c` even and `c < n` is the first matched width, so that path
is **dropped** (killed words stay killed). Odd `L` has one unconstrained
trailing even-index bit, giving a factor `2^(⌈L/2⌉ − ⌊L/2⌋)`. Route B shares no
code with route A and never builds a word.

### 2.4 Route C — closed form (inclusion–exclusion over the live widths)

For a nonempty set `S = {k_1 < … < k_m}` of live widths,

```
|A_S| = ( Π_j C(k_j − k_{j−1}, k_j/2 − k_{j−1}/2) )² · 2^((⌈L/2⌉ − k_m) + (⌊L/2⌋ − k_m)),   k_0 = 0
|cutFree n L| = Σ_{S ⊆ live} (−1)^{|S|} |A_S|,   A_∅ = 2^L
```

(the square because `ev` and `od` are independent; the exponent counts the free
tail bits). No enumeration, no DP, seven binomial products for `n = 8`.

### 2.5 The tables (three routes, byte for byte)

```
   L      0  1  2  3   4   5   6   7    8    9   10    11    12    13     14
 n=5 A     1  2  4  8  12  24  48  96  172  344  688  1376  2752  5504  11008
 n=5 B     1  2  4  8  12  24  48  96  172  344  688  1376  2752  5504  11008
 n=5 C     1  2  4  8  12  24  48  96  172  344  688  1376  2752  5504  11008
 n=8 A     1  2  4  8  12  24  48  96  172  344  688  1376  2576  5152  10304
 n=8 B     1  2  4  8  12  24  48  96  172  344  688  1376  2576  5152  10304
 n=8 C     1  2  4  8  12  24  48  96  172  344  688  1376  2576  5152  10304
```

Route B is cheap, so it was run two lengths further (uncommissioned, no claim
beyond `L = 16`): `n = 5 → 22016, 44032`; `n = 8 → 20608, 41216` at
`L = 15, 16`.

Numerals parsed **out of the sources** and reproduced:

```
A310: (8,8)=172 (8,9)=344 (8,10)=688 (8,11)=1376 (8,12)=2576
A297: (5,6)=48  (5,8)=172 (5,10)=688
A312: 2·|cutFree 8 11| − |cutFree 8 12| = 2·1376 − 2576 = 176   (reproduced)
```

```
PREDICTED  |cutFree 8 13| = 5152     |cutFree 8 14| = 10304
|cutFree 8 L| = 161*2^(L-8) for L = 12,13,14 : True   (n=5: 172*2^(L-8))
n = 8 and n = 5 identical for L <= 11 ; differ at L = 12: 2576 vs 2752
```

**Why `161`.** `2576 = 161·16`, `5152 = 161·32`, `10304 = 161·64`, while the
`n = 5` column is `172·16/32/64`. The deficit `2752 − 2576 = 176 = 11·16` is
therefore carried multiplicatively for every `L ≥ 12`: each extra bit doubles
both columns and the gap. That is the structural content of "the width-6 arm
first bites at `L = 12`".

### 2.6 Continuity: the `176` at `L = 12`, recomputed

```
|cutFree 5 12| = 2752 ; |cutFree 8 12| = 2576 ; difference = 176
matched-at   k=2: 1024   k=4: 576   k=6: 400
first-cut    k=2: 1024   k=4: 320   k=6: 176      (the smallest width that cuts)
intersections {2,4}: 256  {2,6}: 144  {4,6}: 144  {2,4,6}: 64
all 176 deficit words: cut by width 6, and by neither width 2 nor width 4 (176/176)
```

`A312`/`A311`'s closed witness `111001011000` is parsed out of its `#v[...]`
literal and re-evaluated by the *replayed* predicates: `ev = 110010`,
`od = 101100`, matched at `k = 6`, at neither `k = 2` nor `k = 4`,
`a296_cutFreeBelowDec 5 = true`, `7 = false`, `8 = false` — exactly `A312`'s
claim, and the word lies in my recomputed 176-word deficit set.

### 2.7 The two numbers against what the kernel landed while this lane was running

Two Front-A lanes landed `L = 13`/`L = 14` files **while this lane was running**;
they are read here as **text only** (I ran no Lean), and my script does **not**
read them (they are moving files — reading them would make my output depend on
another lane's edits, the trap round 38 already documented). Their md5s at the
time of this read:

```
persist-a-width/A314CutFreeEightThirteen.lean        6d9b18eefea0a69b315f40df4a036683   424 lines
persist-a-width/A315CutFreeTransferRecurrence.lean   00f32294cac023cae8b52eecbb086290   465 lines
```

```
A314  theorem a314_cutFree8_L13 : (a296_cutFreeList 8 13).length = 5152
A315  theorem a315_doubling_ge12 (L : Nat) (hL : 12 ≤ L) :
              a315_census (L + 1) = 2 * a315_census L
A315  theorem a315_census_14 : a315_census 14 = 10304
```

So the two numbers this note derives by three code-disjoint external routes are
**the same two numbers** the kernel now has, arrived at by a third, again
different route (a free-suffix/append-invariance recurrence with correction
terms `4, 20, 176` at `L = 3, 7, 11`). I re-checked A315's recurrence by hand on
my own table: `2·8 − 4 = 12` (L=4), `2·96 − 20 = 172` (L=8),
`2·1376 − 176 = 2576` (L=12), `2·2576 = 5152` (L=13), `2·5152 = 10304` (L=14) —
all six agree with §2.5.

**Provenance, stated plainly.** My runs were complete and byte-identical before
these two files were hashed here; my numbers do not depend on them in any way
(the script never opens them). The cross-check therefore runs *one way*: evidence
→ kernel agreement. It also means my "`161·2^(L−8)` for `L ≥ 12`" structure claim
is now a **kernel theorem** (A315's `a315_doubling_ge12` plus induction from its
`a315_census_12`), not merely a measured pattern — but that theorem is **not
mine**, I did not verify its proof, and nothing in this note should be read as
certifying it. Two independent lanes reaching `5152` and `10304` by disjoint
routes is the strongest thing that can be said here, and it is still not a
substitute for reading the two proofs.

---

## 3. Deliverable 2 — Round149's `N = 10` corridor, re-derived from the source

### 3.1 What is replayed

From `persist-c/Round149RankOneCorridorTenRepair.lean`, by text: `pdFrom`,
`pdOf`, `posListOf`, `realizableL`, `VofL10`, `EofL10`, `rofL10`, `revofL10`
— i.e. the whole trajectory and rank machinery — plus `turn`,
`Direction.left`, `Direction.right`, `move` from `LangtonsAnt.lean`. The
`allLists` enumeration order is irrelevant to counts; I enumerate
`itertools.product((False, True), repeat=10)` (the same set, `2^10 = 1024`
sequences per direction, four directions in source declaration order
`north, east, south, west`).

Semantics as written in the file, and as measured:

* `posListOf d cs` = the `11` positions `p_0 … p_10` of a length-`10` colour
  sequence (relative to `(0,0)`, `pdFrom` seeds the list with the start point);
* `VofL10` = number of **distinct** positions among `t = 0..10`;
* `EofL10` = number of `t ∈ 0..9` whose arc `p_t → p_{t+1}` has not occurred
  before (first-occurrence count over the `10` arcs);
* `rofL10 = E + 1 − V` (`Nat`); `revofL10 = 10 − E`;
* `realizableL` = for every `t` and every `t' < t` with `p_{t'} = p_t` **and no
  intervening visit** (`p_{t'+1} … p_{t−1} ≠ p_t`), the two read colours differ.

Each replayed function was compared with a hand-written twin on **all 4096
pairs** (not a sample): `realizableL, VofL10, EofL10, rofL10, revofL10` agree on
`4096 × 5 = 20 480` evaluations — the axis `SOURCE_REPLAY` and the control
"replayed Front-C functions equal their re-written twins" assert exactly this.
`E + 1 ≥ V` holds on every pair, so the `Nat` truncation never fires, and
directed-arc count = undirected-arc count on every pair (no reversed retrace),
so "undirected" vs "directed" `E` is a non-issue here (measured, not assumed).

### 3.2 The census

```
dir     seqs realizable   rof<=1  real&rof<=1  rof<=1&rev>=2   real&rof<=1&rev>=2  maxrev(rof<=1)  maxrev(real&rof<=1)
north   1024        448      688          386            152                    0                6                   1
east    1024        448      688          386            152                    0                6                   1
south   1024        448      688          386            152                    0                6                   1
west    1024        448      688          386            152                    0                6                   1
TOTAL   4096       1792     2752         1544            608                    0
```

Rank histogram per direction at `N = 10`: all 1024 sequences
`r=0:220, r=1:468, r=2:324, r=3:12`; **realizable only** `r=0:220, r=1:166,
r=2:62` — which is round 38's `880 / 664 / 248` when multiplied by 4, so that
column reproduces too.

### 3.3 Agreement with R149's header — and the reading it requires

```
R149 header  (per direction): 688 / 386 / 152 / 0
re-derived   (per direction): 688 / 386 / 152 / 0
```

**No numeric disagreement.** One reading must be nailed down, though, because
the header labels only the first numeral: it says
"`rofL ≤ 1` count (**fixed d**): **688**", then
"`realizable ∧ rofL ≤ 1` count: **386**", "`rofL ≤ 1 ∧ 2 ≤ revofL`
exists: **TRUE** (152 sequences)", "`realizable ∧ rofL ≤ 1 ∧ 2 ≤ revofL`
exists: **FALSE** (0 sequences)". All four are **per direction**: `386 × 4 =
1544` is precisely the *total* that round 38 reported independently as
"`rofL ≤ 1` on realizable pairs: `1544`", and `688 × 4 = 2752` is my
unrestricted total. So the honest comparison is per direction (`0`
disagreements) with the totals printed alongside (`2752 / 1544 / 608 / 0`), and
the script prints both so that no reader has to guess.

The 152 sequences are exactly the ones `realizableL` filters out. The first one
in enumeration order for every direction is the **all-white** word
`0000000000`: positions `(0,0), (0,1), (0,2), (0,3), (0,0), …` — it returns to
`(0,0)` at `t = 4`, with no intervening visit and the *same* colour as at
`t' = 0`, so `realizableL = false`, while `E = 5 ≤ 9` and `V = 6` give
`rofL = 0`, `revofL = 5`.

### 3.4 The one thing that IS wrong in the inherited material: round 38's §3.3

`research/F9_ROUND38.md` §3.3 says, and its table's column
`max revisit over rof<=1` records, that over the **whole** `rofL ≤ 1` set the
maximum `revisitCount` is `1` at every scanned `N`. **That is false.**

```
N      unrestricted rof<=1   max rev over it   real&rof<=1   max rev over real&rof<=1   rof<=1 & rev>=2
 9                 1552                 5            936                         1                288
10                 2752                 6           1544                         1                608
11                 4848                 7           2560                         1               1216
12                 8416                 8           4232                         1               2272
```

The value `1` is the maximum over the **realizable** subset — which is what the
predecessor in fact computed (its `936 / 1544 / 4232` columns are the
realizable ones and all reproduce). Two consequences, both stated in the note's
`NOTE_R38` line and asserted by controls (one positive, one negative):

1. the sentence and the column **label** are wrong for the unrestricted set;
2. therefore "the emptiness is exactly one revisit short" is the wrong picture
   of the unrestricted set — the corridor is empty because *realizability* is
   what kills the `revofL ≥ 2` sequences (all 152 per direction), not because no
   sequence has two revisits. The corridor claim itself (`0` realizable pairs)
   is unaffected, and it is the claim that matters.

This is a **labelling/claim error in the predecessor note**, not a numeric one;
it does not touch `Round149`, whose `0` is correct.

### 3.5 Archive numerals, and horizons beyond `N = 10`

Hand-written twins only for `N ≠ 10` (the replayed/hand-written equivalence is
established exhaustively at `N = 10`; these rows are labelled as twin-only):

```
N= 9   2048 pairs: realizable 1048   real&rof<=1  936   real&rof=1  392   (round 38: 1048, 936)
N=11   8192 pairs: realizable 3056   real&rof<=1 2560   real&rof=1 1136   (round 38: 3056, 2560)
N=12  16384 pairs: realizable 5200   real&rof<=1 4232   real&rof=1 1976   (round 38: 5200, 4232, 1976)
realizable & rof<=1 & rev>=2 : 0 at N = 9, 10, 11, 12
```

So all five archive numerals (`1048`, `936`, `1792`, `1544`, `4232`) and the
`1976` probe numeral reproduce; `1976` is the **realizable `rofL = 1`** count at
`N = 12` (the unrestricted count is `6160`), which is the labelling note round 38
already made, now asserted both ways.

**Finite horizon.** `N = 13..16` were not re-scanned this round (`hw` twins cost
`4·(2^13+…+2^16) = 491 520` pairs ≈ 75 s and were not commissioned); nothing
here says anything about `N ≥ 13`, and nothing global.

---

## 4. Deliverable 3 — family 18: `CaseI105`'s 54-clause table rechecked

### 4.1 Counts, and a second partition nobody printed before

```
clause defs parsed: 54 = band 0 (18) + band 1 (36)          (CaseI105's 18/36 split: MATCH)
per heading (band 1): E 8, N 10, W 9, S 9 ; band 0: W 9, S 9
heading lists: eastClauses105 8, northClauses105 10, westClauses105 18, southClauses105 18
  -> 8 + 10 + 18 + 18 = 54 : a SECOND partition of the same 54 defs
  -> 18 + 36 = 54 : the band partition
  -> the two partitions agree clause for clause (no duplicate, none missing)
```

Note the shape: `eastClauses105` and `northClauses105` are band-1 only, while
`westClauses105`/`southClauses105` contain band-0 **and** band-1 clauses (18
each). That is why a naive "9 + 9 per heading" reading gives 54 as well, and why
the list-body check is worth doing twice.

### 4.2 Two routes for every clause predicate

Each of the 54 `clause*` defs is (a) **replayed from its own text** by the
interpreter of §1, and (b) **rebuilt from parsed atoms**
`(band, shift, lower-cut (mult, sub), upper-cut mult, parity (mult, value))` —
e.g. `clauseE_b1_r1` parses to `band = 1, shift = 1, lo = (1, 0)` (its lower cut
is `t ≤ o`, *not* `1·t − 1 ≤ o` like `r2..r8`), `hi = 1`, `par = (1, 0)`, and
`clauseN_b1_eq` to the equality form `o = t − 1` (no upper cut, no parity). The
two routes were compared on `t ∈ [−3, 12] × the whole band window` =
**39 114 comparisons**, `CLAUSE_MATCH=MATCH`, and the atom extractor *fails
loudly* on a non-arithmetic body (negative control).

### 4.3 `t = 4` and `t = 5`: exhaustive, replayed minimal witnesses

All `54/54` clauses are inhabited at `t = 4` and all `54/54` at `t = 5`. Minimal
witness `L` (`t=4 / t=5`), by exhaustive scan of each clause's own band window,
evaluated by the replayed predicate:

```
clauseW_b0_A 1/1   clauseW_b0_r1 3/4   clauseW_b0_r2 7/9   clauseW_b0_r3 11/14
clauseW_b0_r4 15/19  clauseW_b0_r5 19/24  clauseW_b0_r6 23/29  clauseW_b0_r7 27/34
clauseW_b0_r8 31/39  clauseS_b0_A 0/0   clauseS_b0_r1 4/5   clauseS_b0_r2 8/10
clauseS_b0_r3 12/15  clauseS_b0_r4 16/20  clauseS_b0_r5 20/25  clauseS_b0_r6 24/30
clauseS_b0_r7 28/35  clauseS_b0_r8 32/40
clauseE_b1_r1 39/49  clauseE_b1_r2 43/54  clauseE_b1_r3 47/59  clauseE_b1_r4 51/64
clauseE_b1_r5 55/69  clauseE_b1_r6 59/74  clauseE_b1_r7 63/79  clauseE_b1_r8 67/84
clauseN_b1_A 36/45   clauseN_b1_eq 38/48  clauseN_b1_r1 40/50  clauseN_b1_r2 42/53
clauseN_b1_r3 46/58  clauseN_b1_r4 50/63  clauseN_b1_r5 54/68  clauseN_b1_r6 58/73
clauseN_b1_r7 62/78  clauseN_b1_r8 66/83
clauseW_b1_A 35/44   clauseW_b1_r1 39/49  clauseW_b1_r2 43/54  clauseW_b1_r3 47/59
clauseW_b1_r4 51/64  clauseW_b1_r5 55/69  clauseW_b1_r6 59/74  clauseW_b1_r7 63/79
clauseW_b1_r8 67/84
clauseS_b1_A 36/45   clauseS_b1_r1 40/50  clauseS_b1_r2 42/53  clauseS_b1_r3 46/58
clauseS_b1_r4 50/63  clauseS_b1_r5 54/68  clauseS_b1_r6 58/73  clauseS_b1_r7 62/78
clauseS_b1_r8 66/83
```

(The arithmetic minimal `L` from the parsed atoms equals this exhaustive minimum
for all 54 clauses at both `t` — that is a control.) Beyond the commissioned
pair, an explicit witness is produced and **checked by the replayed clause** for
every `(clause, t)` with `t ∈ [4, 200]`: `10638/10638 = 54 × 197`.

### 4.4 Round140-style cross-clause threshold map

Round 140/148's shape is: a *least-horizon map over a dictionary*, with
tightness at `T − 1` and non-vacuity at `T`. Transposed to the clause table
(dictionary = the 54 clauses, horizon = `t`), the least `t ≥ 1` at which each
clause is inhabited is:

```
T = 1 : 23 clauses (clauseW_b0_r1..r8, clauseN_b1_eq, clauseN_b1_r2..r8, clauseS_b1_r2..r8)
T = 3 : 31 clauses (clauseW_b0_A, clauseS_b0_A, clauseS_b0_r1..r8, all 8 clauseE_b1_*,
                    clauseN_b1_A, clauseN_b1_r1, clauseW_b1_A, clauseW_b1_r1..r8,
                    clauseS_b1_A, clauseS_b1_r1)
max T = 3 ; map values {1, 3}
tightness : at t = 2 exactly those 31 clauses have NO witness
non-vacuity : all 54 are inhabited at t = 3
```

### 4.5 What this says about `FAM18_TMIN = 5` — nothing, and that is the result

`m105`'s zero set is re-derived from the replayed `m105`
(`m105 t = 2·((t−1)/2) − 2`, `Int` division = floor, i.e. `lean_div(-3,2) = -2`):

```
{ t : m105 t = 0 } over all of Int   = [3, 4]      (scanned −1000..1000, plus the parity split)
{ t : m105 t = 0 } on [4, 200]       = [4]
```

So `m105 t = 0 ⟺ t = 4` is **false over ℤ** (`t = 3` is a zero too) — which is
exactly why every family-18 lemma carries `4 ≤ t`, and why that hypothesis is
load-bearing. The `t = 5` horizon came from *that* zero set, not from the clause
table — and the clause table cannot witness it: it is inhabited at `t = 4`
(and at `t = 3`, out of the family domain) for every one of its 54 clauses.
Bands `2` and `3` are **absent** from `CaseI105`, which says itself that the
table is a mechanical extrapolation from the family-17 (q = 7) table and is
"COUNTING + KERNEL WITNESS FACTS ONLY; NOT COMPLETENESS". `FAM18_TMIN = 5`
therefore stays an **EXTRAPOLATION**, and this lane adds no clause to any
family ledger.

Mutant control: `m105 → m105 − 3` empties **53 of the 54** clauses at `t = 4`;
the survivor is `clauseN_b1_eq`, which never mentions `m105` (`o = t − 1`) —
i.e. the mutant has teeth and the exception is explainable, not accidental.

---

## 5. Controls — `SELFTEST_PASS=68/68` (45 positive, 23 negative)

**Positive (45), grouped.**

*cutFree*: route A = route B for `n ∈ {5,8}`, `L = 0..14` (30 points); route A =
route C for `L = 0..14`; the `n = 8` head `1,2,4,8,12,24,48,96,172,344,688,1376,
2576`; the `n = 5` head; `n = 8 ≡ n = 5` for `L ≤ 11` and `≠` at `L = 12`;
`161·2^(L−8)` and `172·2^(L−8)`; route B at `L = 15, 16` still doubling; the
`A310`/`A297` numerals parsed and reproduced; `L = 13/14` on all three routes;
the collapsed criterion as the only route-B input; the `176` deficit with
`176/176` width-6-only; matched-at `1024/576/400`; first-cut `1024/320/176`; the
three intersections `256/144/144`; `A312`'s `2·1376 − 2576 = 176`; `A312`'s
word `111001011000` reproduced bit for bit and placed in the deficit set.

*Front C*: replayed = hand-written on all `4096 × 5` evaluations; `4096` pairs;
totals `1792 / 2752 / 1544 / 0`; round 38's `1792 / 1544`; archive
`1048 / 936 / 1976 / 4232`; realizable rank histogram `880 / 664 / 248`;
`E + 1 ≥ V` on all pairs; no reversed retrace on all pairs; R149's `152`
sequences all exhibit an explicit realizability violation; the corridor empty at
`N = 9..12`; the four R149 definition texts parse as claimed (9 patterns);
left/right swap is a grid reflection (count unchanged, `448`); max revisit over
the realizable set is `1`.

*Family 18*: `18 + 36 = 54`; the two list partitions agree clause for clause;
the heading/band split `8/10/9/9` and `9/9`; all 54 inhabited at `t = 4`; all 54
at `t = 5`; arithmetic minimal `L` = exhaustive minimal `L`; `10638/10638`
replayed witnesses for `t ∈ [4,200]`; the threshold map measured, `T ≤ 4`,
tight at `T − 1`, non-vacuous at `T`; `m105` zeros `{3,4}` / `{4}`.

**Negative (23), the ones that keep the positives honest** (in the script's
own order, with the measured numerals where the run printed them):

1. `|cutFree 8 12| ≠ 4096` — the criterion is not a relabelled `2^L`.
2. `|cutFree 8 12| ≠ 2752` — the `n = 5` column breaks at `n = 8`.
3. `5152 ≠ 2·2752 = 5504` — "double the `n = 5` value" is a wrong prediction.
4. dropping the `od` half of the `k = 2` equation changes the count
   (`1024` words appear that the full criterion rejects).
5. a one-unit perturbation of the route-B table is caught by the comparator.
6. the deficit is neither `0` nor `224` at `L = 12`.
7. the `152` corridor sequences at `N = 10` are **not** realizable.
8. round 38's §3.3 claim (max revisit `= 1` over the WHOLE `rofL ≤ 1` set) is
   false at `N = 10` — measured `6`.
9. a realizable-only filter cannot be dropped: `152` sequences leave the set
   when realizability is imposed.
10. a non-geometric turn rule (`never turn`) changes the realizable count:
    `1024` vs `448`.
11. dropping the "no intermediate visit" filter changes it too: `438` vs `448`.
12. `m105 5 = 2 ≠ 0`.
13. `m105 3 = 0`, so `m105 t = 0 ⟺ t = 4` is false over ℤ.
14. the family-18 clause count is neither `12` (`CaseI95`'s band-1-only prefix)
    nor `54`-in-band-1 — `CaseI105` really is `18 + 36`.
15. the clause reader rejects a non-arithmetic body (`natAbs (L + t)`).
16. `clauseE_b1_r1` fails at `o = t − 1` — its lower cut is load-bearing.
17. `m105 − 3` empties `53/54` at `t = 4`; the survivor is `clauseN_b1_eq`,
    which never mentions `m105`.
18. the parity conjunct is load-bearing: wrong-parity `L` satisfies the cuts but
    not the clause.
19. restricting the witness search to band 0 loses **every** band-1 witness at
    `t = 4`.
20. the `A310` numeral parser has teeth (a mutated `2570` is not `2576`).
21. round 38's `936` is the **realizable** `rofL ≤ 1` count at `N = 9`, not the
    unrestricted one (`1552`).
22. the `176` deficit is not explained by widths 2 or 4 alone.
23. `A312`'s `k = 6` witness is **not** cut-free at `n = 8`.

---

## 6. Verbatim verdict lines of the four required runs

All four were actually run, with `rc = 0`:

```
$ python3 scripts/fam_census_round39.py --all          -> rc 0   (169 lines)
SELFTEST_PASS=68/68 (positive 45/45, negative controls 23/23)
SEMANTICS=MATCH (source-text patterns 15/15)
SOURCE_REPLAY=MATCH (atoms 83/83 (core 29 + family-18 clauses 54), comparisons 59594)
CUTFREE_AB=MATCH (route A vs column DP, n in {5,8}, L = 0..14: 30 points, mismatches [])
CUTFREE_C=MATCH (route A vs inclusion-exclusion, L = 0..14: mismatches [])
A310_GATED=MATCH (A310 [((8, 8), 172), ((8, 9), 344), ((8, 10), 688), ((8, 11), 1376), ((8, 12), 2576)] / A297 [((5, 6), 48), ((5, 8), 172), ((5, 10), 688)] parsed; mismatches [])
PREDICT_13_14=MATCH (A/B/C all give L=13:5152 L=14:10304)
R149_SYMMETRY=MATCH (rofL<=1 identical over the 4 directions: [688, 688, 688, 688])
R149_CORRIDOR=MATCH (per-direction (replayed) (688, 386, 152, 0) vs header (688, 386, 152, 0))
FAM18_CLAUSES=MATCH (band-0 18 + band-1 36 = 54 (CaseI105 claims 18 + 36 = 54))
CLAUSE_MATCH=MATCH (replayed clause vs rebuilt-from-atoms predicate, t in -3..12 x the whole band window: 39114 comparisons, mismatches [])
INHABITED=MATCH (54/54 at t=4, 54/54 at t=5, 10638/10638 for t in [4,200] (all replayed))
DISAGREEMENT_COUNT=0
TIER: EVIDENCE.  Nothing here enters the Lean trust base.
```

```
$ python3 scripts/fam_census_round39.py --selftest     -> rc 0   (72 lines)
  PASS NEG  round 38's `rofL<=1` at N=9 (936) is the REALIZABLE subset count, not the unrestricted count
  PASS NEG  the 176 deficit is not explained by widths 2 or 4 alone
  PASS NEG  the k = 6 witness is NOT cut-free at n = 8
SELFTEST_PASS=68/68 (positive 45/45, negative controls 23/23)
DISAGREEMENT_COUNT=0
TIER: EVIDENCE.  Nothing here enters the Lean trust base.
```

```
$ python3 scripts/fam_census_round39.py --quiet        -> rc 0   (14 lines)
SELFTEST_PASS=68/68 (positive 45/45, negative controls 23/23)
SEMANTICS=MATCH (source-text patterns 15/15)
SOURCE_REPLAY=MATCH (atoms 83/83 (core 29 + family-18 clauses 54), comparisons 59594)
CUTFREE_AB=MATCH (route A vs column DP, n in {5,8}, L = 0..14: 30 points, mismatches [])
CUTFREE_C=MATCH (route A vs inclusion-exclusion, L = 0..14: mismatches [])
A310_GATED=MATCH (A310 [((8, 8), 172), ((8, 9), 344), ((8, 10), 688), ((8, 11), 1376), ((8, 12), 2576)] / A297 [((5, 6), 48), ((5, 8), 172), ((5, 10), 688)] parsed; mismatches [])
PREDICT_13_14=MATCH (A/B/C all give L=13:5152 L=14:10304)
R149_SYMMETRY=MATCH (rofL<=1 identical over the 4 directions: [688, 688, 688, 688])
R149_CORRIDOR=MATCH (per-direction (replayed) (688, 386, 152, 0) vs header (688, 386, 152, 0))
FAM18_CLAUSES=MATCH (band-0 18 + band-1 36 = 54 (CaseI105 claims 18 + 36 = 54))
CLAUSE_MATCH=MATCH (replayed clause vs rebuilt-from-atoms predicate, t in -3..12 x the whole band window: 39114 comparisons, mismatches [])
INHABITED=MATCH (54/54 at t=4, 54/54 at t=5, 10638/10638 for t in [4,200] (all replayed))
DISAGREEMENT_COUNT=0
TIER: EVIDENCE.  Nothing here enters the Lean trust base.
```

```
$ python3 scripts/fam_census_round39.py               -> rc 0   (32 lines, summary)
fam_census_round39.py -- Round 39 lane F9 -- summary
TIER: EVIDENCE -- external exact computation, not a theorem.

1. |cutFree 8 L| (three code-disjoint routes agree on every point)
     L = 12 -> 2576   (matches the gated A310 numeral)
     L = 13 -> 5152   (PREDICTION)
     L = 14 -> 10304   (PREDICTION)
     control width n = 5: L = 12 -> 2752 (the n = 5 column is 172*2^(L-8))

2. Round 149 N = 10 corridor, re-derived from the Lean source
     per direction: rofL<=1 688 ; realizable & rofL<=1 386 ; rofL<=1 & rev>=2 152 ; realizable & rofL<=1 & rev>=2 0
     totals over 4 x 1024 colour sequences: realizable 1792, rofL<=1 2752, corridor 0
     R149 header 688 / 386 / 152 / 0 : reproduced per direction.

3. family 18 (CaseI105): 54 clauses = 18 band 0 + 36 band 1
     all 54 inhabited at t = 4 and at t = 5 ; a replayed witness exists for every t in [4, 200]
     least t with a witness: map values [1, 3], maximum 3 -- so no clause of the published table requires t = 5

SELFTEST_PASS=68/68 (positive 45/45, negative controls 23/23)
...
DISAGREEMENT_COUNT=0
TIER: EVIDENCE.  Nothing here enters the Lean trust base.
```

Bad CLI: `python3 scripts/fam_census_round39.py --nope` → `rc 2` (argparse).

The three `NOTE` lines printed by `--all` (reproduced verbatim in §3.3, §3.4,
§4.5) are: `R149 READING`, `ROUND 38 CORRECTION (NOTE_R38)`, `FAM18_TMIN`.

---

## 7. Reproducibility

```
$ python3 scripts/fam_census_round39.py --all > run1 ; python3 ... > run2 ; cmp run1 run2   -> rc 0
  md5 eaed461d23c9b98dac46e96c3cf434c8   169 lines   (byte-identical, twice)
$ python3 scripts/fam_census_round39.py --selftest > run1 ; python3 ... > run2 ; cmp run1 run2 -> rc 0
  md5 540de3fb5661e6cc07e73a2009eedb98    72 lines   (byte-identical, twice)
$ python3 scripts/fam_census_round39.py --quiet   -> md5 3c07db543fd52796b7977c82dc9b1d1c   14 lines
$ python3 scripts/fam_census_round39.py           -> md5 e0e7bb7bc7066655e98d222e3c2390d2   32 lines
$ python3 scripts/fam_census_round39.py --nope    -> rc 2
```

Wall clock `≈ 35–70 s` per run (all four modes build the same objects; the cost
is dominated by the replayed Front-C census, `4096` pairs × 5 replayed
functions, and by route A's `2·32 767` words).

Determinism: no clock, no randomness, no `hash()`-dependent ordering, no set
iteration in any printed order, no environment reads; every printed order is a
list order or a `sorted()` order.

Inputs (md5 = change detector, not authenticity), all opened as text:

```
LangtonsAnt.lean                                        d8967292029e5c72a93a0792b445823c   287
persist-a-width/A219Parity.lean                         f8b1045d9ad2c7a5ec6e7f2f859f7497   607
persist-a-width/A234AllEightN8Survivors.lean            c8732535e4455871739ba6e122177b49   619
persist-a-width/A243ArbitraryEvenTowerFamilies.lean     4f573fe8bbcde9314f71e78791fa0b6e   566
persist-a-width/A295CutFreenessWidthStructure.lean      021b511a6a990051ff0bd933812ce92f   339
persist-a-width/A296CutFreeSurvivorType.lean             356e00e71652c7ccdeda48055456dcdb   271
persist-a-width/A297CutFreeDensityThreePoints.lean       36008f94bb33fa2f463b72dd4c586057   155
persist-a-width/A310CutFreeEightTwelveRepair.lean         75b2d32d5ce55c88509494b74597acf8   964
persist-a-width/A311CutFreeEightDeficitStructure.lean     a7b630f32e4748e1f623824cfb25b338   426
persist-a-width/A312CutFreeEightDeficitIdentity.lean      34a8e3a54f366b56c70e4c6663b7c57a   216
persist-c/Round149RankOneCorridorTenRepair.lean           6bfa83d24ef6306c85ebbc17499e55d0  1278
persist-d/CaseI95EighteenthFamilyPrefix.lean             9534d5dbcbf5d8a26d687ef4660c702b   891
persist-d/CaseI105Family18Q8ClauseTable.lean             faee13b03ef92b1e6743f818809f30dd  1208
```

A changed md5 means every number here must be re-measured. `A219`, `A234`,
`A243`, `A295`, `A296`, `A310`, `A311`, `LangtonsAnt.lean` and `CaseI95` match
the md5s round 38 printed, i.e. those files did not move during this round.

---

## 8. What this does **NOT** claim (mandatory)

* **Not a theorem.** Everything here is external exact computation; nothing was
  compiled, proved, or checked by any kernel.
* **No `.lean` written / compiled / imported / modified; no `.olean` read or
  opened; no `lake build`; `SingleBlackEarly`/`SingleBlackFull` untouched.**
* **`5152` and `10304` are EVIDENCE here, not proofs.** They are unverified
  *by this lane* (no Lean was run, no `.olean` opened). Two concurrent
  Front-A landings now assert both as kernel results/`decide` evaluations
  (§2.7); I quote them, I did not verify them, and my numbers do not depend
  on them. Before either numeral is quoted as a theorem, A314/A315's own
  `#print axioms` audits must be read by someone who ran the kernel.
* **`A314`/`A315` (§2.7) are quoted, not verified.** They landed concurrently,
  they are read as text only, and this lane ran no Lean: their proofs, their
  trust base and their `#print axioms` audits are that lane's claim, not mine.
* **They count words under the uniform transport `a296_toBlock w = (r,r,r,r)`.**
  Nothing here derives that shape from a trajectory. If a kernel lane's `L = 13`
  census disagrees with `5152`, the first thing to check is **not** the DP but
  whether its transport still replicates the row four times.
* **`L > 16` is UNVERIFIED** (route B would still be free, but nothing beyond
  16 is commissioned or claimed). Route A stops at `L = 14`.
* **`t > 200` is UNVERIFIED** for family 18; the clause replay grid is
  `t ∈ [−3, 12]`, inhabitation is exhaustive at `t = 4, 5`, and the explicit
  witnesses cover `t ∈ [4, 200]`. `t < −3` except for `k105`/`o105`
  (`t ∈ [−8, 40]`) is unverified.
* **Family-18 bands 2 and 3 are absent** from `CaseI105`, and the table is a
  mechanical extrapolation from family 17, *not* a BFS census. `FAM18_TMIN = 5`
  therefore stays an **EXTRAPOLATION**, and family 18 is unproved and in no
  family ledger.
* **Front C:** the emptiness is a finite-window statement at `N = 9..12` (with
  the replayed census at `N = 10`). It says nothing about `N ≥ 13`, nothing
  global, nothing asymptotic. `Round149`'s and `Round139`'s global Props stay
  unasserted; this lane re-derived numbers, it did not prove anything.
* **Nothing here enters the Lean trust base** — not as a theorem, not as a
  hypothesis, not as a checked numeral.
* The replayer of §1 is a *parser/evaluator*, not a type checker: it cannot
  catch a type error, only a change in the text's arithmetic/combinatorial
  content.

---

## 9. What remains unproved, and what in the brief was wrong

**Unproved, and likely to stay so on this side of the kernel divide:**
`|cutFree 8 L| = 161·2^(L−8)` for all `L ≥ 12` is now measured at three points
(`L = 12, 13, 14`) on two code-disjoint routes plus a closed form, but it is a
pattern, not a proof — the honest statement is "the deficit is multiplicative
over the scanned window", not "forever". The `176` is explained *at* `L = 12`
(the width-6-exclusive set, with `0` co-killed), and that explanation now
generalises only in the arithmetic sense that the gap doubles. The Front-C
corridor is empty at every horizon this lane or its predecessors scanned, and
that is all: `rUsedUpTo = 1 ∧ 2 ≤ revisitCount` remains an open target, and the
one thing the round did establish is *why* the finite emptiness looks the way it
does — `realizability`, not rank, is what removes the two-revisit sequences
(152 of them per direction at `N = 10`). Family 18's 54 clauses are counting
facts about an extrapolated table: every one is inhabited at `t = 4` and
throughout `[4, 200]`, so the table witnesses nothing about the `t = 5` horizon,
and bands 2/3 are missing. No number in this note is proved, and none should be
quoted without the word *evidence*.

**Where the brief (or the material the brief told me to trust) was wrong or
loose:**

1. **`F9_ROUND38.md` §3.3 and its table column** (the note I was told to
   succeed): "the maximum `revisitCount` over the **whole** `rofL ≤ 1` set is
   `1` at every `N`" is **false** — it is `5, 6, 7, 8` at `N = 9..12`, and `152`
   sequences per direction at `N = 10` have `rofL ≤ 1` with `revofL ≥ 2`. The
   value `1` is the maximum over the **realizable** subset (which is what was
   actually computed; round 38's numeric columns all reproduce). This is the
   only substantive error I found in the inherited material, it is a labelling
   plus over-claim error, and it is asserted both ways in the controls.
2. **`Round149`'s header labels only one numeral as per-direction.** All four
   are per-direction; the totals are `4×` (`2752 / 1544 / 608 / 0`). Read the
   header as totals and you get a fake disagreement with round 38's `1544`.
3. **The brief's item 3 calls the `18 / 36` split a "band-1 clause table".**
   The `18` are **band 0**; the `36` are band 1 (`CaseI105`'s own header says
   exactly that, and the brief's context line was right — only item 3's wording
   is off).
4. **The brief names `A296*.lean / A312…lean` as the source of
   `a296_cutFreeList` / `a296_evOd` / `a296_toBlock` / `MatchAt`.** They live in
   `A296` (and `MatchAt` in `A219`); `A312` only imports them and re-proves the
   `L = 12` deficit identity `2·1376 − 2576 = 176`. Minor, but it matters for
   md5-based change detection.
5. **`A296`'s own docstring** still claims a cut-free density of
   `43/64 ≈ 0.672` "at every even `L ≥ 6`". The kernel-checked numeral is
   `48` at `L = 6` (`A297`, and my `n = 5, L = 6` entry), so `43/64` is
   stale/wrong prose in `A296`. `A297` already corrects it; I reproduce `48`.
6. **My own reading at the start** was that `688 / 386 / 152 / 0` looked
   inconsistent with round 38's `1544` — it is not; `386 × 4 = 1544`. The
   script now prints the per-direction numbers *and* the totals, so this
   ambiguity cannot bite the next reader.

---

## 10. Files, and the one-command check

```
scripts/fam_census_round39.py     fc2593d1f68f9802a49940b8f19e946c   2551 lines
research/F9_ROUND39.md            (this note)
```

```
cd /root/langtonsant
python3 scripts/fam_census_round39.py --all        # full report + controls  (rc 0)
python3 scripts/fam_census_round39.py --selftest   # controls only           (rc 0)
python3 scripts/fam_census_round39.py --quiet      # verdicts only           (rc 0)
python3 scripts/fam_census_round39.py              # summary                 (rc 0)
```

`--all` exits `0` only when **every** axis is `MATCH` **and** all 68 assertions
pass; any failed assertion or `MISMATCH` prints `*** DISAGREEMENT ***` with the
axis detail and exits `1` (verified by injecting a one-unit perturbation into
route B: `CUTFREE_AB` and `PREDICT_13_14` flipped to `MISMATCH`,
`DISAGREEMENT_COUNT=3`, `all_ok()` false).
