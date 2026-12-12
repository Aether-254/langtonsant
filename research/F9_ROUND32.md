FILE=scripts/fam_census_round32.py LANE=F9 md5=40a68ec2dd36d718d0b2ef4143109923

# Round 32 / lane F9 — witness-census extension and independent numeric re-checks

TIER: **EVIDENCE**. External exact-integer computation outside the Lean kernel.
Nothing below is a theorem, nothing below entered the trust base, and **no
`.lean` file was written, compiled, modified or invoked** by this lane.

Run it:

```
cd /root/langtonsant
python3 scripts/fam_census_round32.py --all
python3 scripts/fam_census_round32.py --selftest-only
```

Two consecutive `--all` runs are byte-identical (`cmp <(...) <(...)` → clean).
Final observed self-test result:

```
assertions: 30 PASS / 30 total  (positive 20/20, negative controls 10/10)
SELFTEST_PASS=30/30
TIER: EVIDENCE.  Nothing here enters the Lean trust base.
```

**Lead post-gate note (round 32).** The lane first shipped this line as
`SELFTEST_PASS=20/30`, printing `pos_pass` over `pos+neg` — the *same*
"number that looks like a failure rate inside a gate log" defect flagged in the
round-30 record. All 30 assertions did pass (20 positive, 10 negative); only the
label was wrong. The Lead fixed it to `SELFTEST_PASS=<passed>/<total>`
(one line, `fam_census_round32.py:834`) and re-ran both `--selftest-only` and
`--all`, which now print `SELFTEST_PASS=30/30`; md5 moved from
`43dedf57…` to `40a68ec2…` and this header was updated to match.

This round found **no disagreement** with the round-29/30/31 lanes or with
A299/A296/Round141 on the axes below. If any of the checks had disagreed, the
script prints `*** DISAGREEMENT ***` / `*** MISMATCH ***` and exits non-zero;
none fired.

---

## 0. Answers in one screen

| item | value recomputed this round | status |
| :--- | :--- | :--- |
| `{t in 4..200 : m95 t = 0}` | **{4}** | agrees with F9_ROUND31 |
| `{t in Z : m95 t = 0}` | **{3, 4}** | agrees with F9_ROUND31 |
| `{t in 4..200 : m86 t = 0}` | **{4}** | agrees with F9_ROUND31 |
| `{t in Z : m86 t = 0}` | **{3, 4}** | agrees |
| `N/b3/#18` at `t=4` | **0 solutions — EMPTY** | agrees |
| `N/b3/#18` at `t=5` | **1 solution — `L=123`** | agrees |
| `W/b2/#16` at `t=4` | **0 solutions — EMPTY** | agrees |
| `W/b2/#16` at `t=5` | **1 solution — `L=79`** | agrees |
| A299 two-xor counts for `L=6,8,10,12` | **16, 64, 256, 1024** = `2^(L-2)` | agrees |
| A296 cut-free counts for `L=6,8,10` | **48, 172, 688** | agrees |
| Round141 thresholds `T(w)` | **15, 16, 23, 16** for `{blank, singleBlack(0,0), twoBlack, twoBlackDiag}` | agrees |

---

## 1. Source inputs and method

The script does **not** import any earlier census module. It reads source bytes
and hashes them, then parses the Lean definition bodies it needs with its own
small tokenizer / recursive-descent parser / AST interpreter. Lean's `Int`
division and remainder are implemented explicitly as Euclidean `ediv`/`emod`.

Key inputs read this run (md5 is a change detector, not an authenticity claim):

| file | md5 | lines |
| :--- | :--- | ---: |
| `scratch-codex/persist-d/CaseI95EighteenthFamilyPrefix.lean` | `9534d5dbcbf5d8a26d687ef4660c702b` | 892 |
| `scratch-codex/persist-d/CaseI86SeventeenthFamilyPrefix.lean` | `59fb402736f021d9a3833da35d51d264` | 863 |
| `scratch-codex/persist-d/CaseI90SeventeenthFamilyExtend.lean` | `e784eed1c730c6604c34558ba8ac1fe1` | 985 |
| `scratch-codex/persist-a-width/A299CutFreeThreeQuarterBound.lean` | `e091e4fcf22695cf2d094fa4f2e5ac2a` | 353 |
| `scratch-codex/persist-a-width/A296CutFreeSurvivorType.lean` | `356e00e71652c7ccdeda48055456dcdb` | 272 |
| `scratch-codex/persist-c/Round141RankUsedPerWordThreshold.lean` | `81d05e32c43b13de78a2e53eb518757b` | 297 |
| `scratch-codex/persist-c/r69_rank_defs.lean` | `c2208257be757921a3d981f5cc9f6500` | 297 |
| `LangtonsAnt.lean` | `d8967292029e5c72a93a0792b445823c` | 288 |
| `research/F9_ROUND31.md` | `9ab042ac2f21d104c89f9f4bd23c1891` | 484 |

---

## 2. `m95` and `m86` zero sets

`m95` is read, not remembered, from
`CaseI95EighteenthFamilyPrefix.lean:63`:

```
def m95 (t : Int) : Int := 2 * ((t - 1) / 2) - 2
```

`m86` is read from `CaseI86SeventeenthFamilyPrefix.lean:61` and is the same
formula.

Observed:

```
{t in 4..200 : m95 t = 0} = [4]
{t in Z      : m95 t = 0} = [3, 4]
{t in 4..200 : m86 t = 0} = [4]
{t in Z      : m86 t = 0} = [3, 4]
m95 at t=4,5,6: [0, 2, 2]
m86 at t=3,4,5: [0, 0, 2]
```

The all-integer answer is not just a wide scan: the script states the exact
derivation `2*((t-1)/2)-2 = 0 ⇔ (t-1)/2 = 1 ⇔ t-1 ∈ [2,4) ⇔ t ∈ {3,4}`.
A scan over `-1000..1000` corroborates `[3, 4]`.

**Comparison to F9_ROUND31:** it reports family-domain `{4}` and all-integer
`{3,4}` for both `m86` and `m95`. This run **agrees**; no disagreement to flag.

---

## 3. Fourth independent path for two case classes

The two classes are the two family-17 census classes that round 29/30/31 named
as the `t=4` casualties:

* `N/b3/#18` (north branch, index 18, band `k=3`);
* `W/b2/#16` (west branch, index 16, band `k=2`).

Their clause texts are **parsed out of** `pred90` in
`CaseI90SeventeenthFamilyExtend.lean:138`, then interpreted by the independent
expression evaluator. The solution sets are computed by scanning each clause’s
own band and the cap window, not by consulting any earlier census.

Observed source clauses:

```
N/b3/#18:
  k86 t L = 3
  ∧ t ≤ L - 3 * (8 * t - 1)
  ∧ L - 3 * (8 * t - 1) ≤ t + m86 t
  ∧ (L - 3 * (8 * t - 1) + t) % 2 = 1

W/b2/#16:
  k86 t L = 2
  ∧ 0 ≤ L - 2 * (8 * t - 1)
  ∧ L - 2 * (8 * t - 1) ≤ m86 t - 1
  ∧ (L - 2 * (8 * t - 1)) % 2 = 1
```

Observed exact results:

| class | `t` | `cap86 t` | `m86 t` | solutions | verdict |
| :--- | ---: | ---: | ---: | :--- | :--- |
| `N/b3/#18` | 4 | 97 | 0 | `[]` | **EMPTY** |
| `N/b3/#18` | 5 | 124 | 2 | `[123]` | non-empty |
| `W/b2/#16` | 4 | 97 | 0 | `[]` | **EMPTY** |
| `W/b2/#16` | 5 | 124 | 2 | `[79]` | non-empty |

So both classes are empty at `t=4` and each has exactly one solution at `t=5`,
matching the `t=5` witnesses `(123,true)` / `(79,false)` recorded by the earlier
lanes. **No disagreement.**

---

## 4. A299 two-xor quarter

A299 claims `a299_k2_fraction`: for `L ≥ 4`, exactly `2^(L-2)` words satisfy
`b0 ≠ b2 ∧ b1 ≠ b3`. This run re-implements that predicate directly from the
`a299_two_xor_dec` definition and enumerates all `2^L` words for the requested
lengths:

| `L` | two-xor count | total words | `2^(L-2)` | result |
| ---: | ---: | ---: | ---: | :--- |
| 4 | 4 | 16 | 4 | match |
| 6 | 16 | 64 | 16 | **match** |
| 8 | 64 | 256 | 64 | **match** |
| 10 | 256 | 1024 | 256 | **match** |
| 12 | 1024 | 4096 | 1024 | **match** |

The requested `L ∈ {6,8,10,12}` check therefore confirms A299’s `2^(L-2)`
claim on those lengths by an independent enumeration. **No mismatch.**

---

## 5. A296 cut-free counts: 48 / 172 / 688

This is a from-scratch implementation of the A296 transport:

* `a296_evOd`: even-index bits → `ev`, odd-index bits → `od`;
* `a296_toBlock`: one row `(ev, od)` replicated four times;
* `prefBlock k`: take the first `k` bits of each half;
* `MatchAt k (B0,B1,B2,B3)`: the four `Width` and `ones/sgn` equations used by
  `A219.MatchAt`;
* `CutFreeBelow 5`: no matched prefix for `1 ≤ k < 5`.

It does not call or import A296/A219/A234. Enumerating all words gives:

| `L` | cut-free count | expected | result |
| ---: | ---: | ---: | :--- |
| 6 | **48** | 48 | **match** |
| 8 | **172** | 172 | **match** |
| 10 | **688** | 688 | **match** |

The control `n = 4` on `L=8` gives `192`, not `172`, so the cut-free check has
teeth. **No mismatch.**

---

## 6. Round141 per-word thresholds

The four reference boards are taken from their source definitions:

* `blank` — no black cells;
* `singleBlack(0,0)` — black at `(0,0)`;
* `twoBlack` — black at `(1,0)` and `(2,0)`;
* `twoBlackDiag` — black at `(0,0)` and `(1,1)`.

All start at the origin heading north. The script simulates the ant and computes
both:

* `rUsedUpTo = EupTo + 1 - VupTo` from distinct vertices/undirected edges;
* `qUsed` from first-edge traversals whose landing cell is not fresh.

For every word and every `N=0..24`, the two agree. First horizon with rank `4`:

| word | `T(w)` | `r(T-1)` | `r(T)` | claimed |
| :--- | ---: | ---: | ---: | ---: |
| `blank` | **15** | 3 | 4 | 15 |
| `singleBlack(0,0)` | **16** | 3 | 4 | 16 |
| `twoBlack` | **23** | 3 | 4 | 23 |
| `twoBlackDiag` | **16** | 3 | 4 | 16 |

Observed rank sequences `N=0..24`:

```
blank             [0,0,0,0,1,1,1,1,2,2,2,2,2,3,3,4,4,4,4,4,4,4,4,5,5]
singleBlack(0,0)  [0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,4,4,4,4,4,4,4,4,5]
twoBlack          [0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,3,3,3,3,3,3,3,3,4,4]
twoBlackDiag      [0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,4,4,4,4,4,4,4,4,5]
```

The tuple is exactly `{15,16,23,16}`. A reversed-turn mutant changes the tuple
(for example `twoBlack` becomes `19`), so this is a live check. **No mismatch.**

---

## 7. Self-test inventory

Observed: **30/30 pass** — **20 positive** and **10 negative/control**
assertions, printed as `SELFTEST_PASS=30/30` (passed over total; the lane's
first draft mislabelled this `20/30`, corrected by the Lead — see the note above).

Positive controls include: both `m95` zero sets, both `m86` zero sets, the four
class emptiness/non-emptiness facts, the two `t=5` witnesses (`L=123`, `L=79`),
the A299 quarter at four lengths, the three A296 counts, the four Round141
thresholds, and `rUsedUpTo == qUsed` on all four words for `N=0..24`.

Negative controls include: a shifted `m95`, a shifted `m86`, the adjacent north
and west classes, an A299 predicate with `b1 ≠ b3` removed, cut-free with
`n=4`, a reversed-turn Round141 mutant, the `t=3` boundary of the all-integer
zero set, non-universality of rank `4` at `N=15`, and malformed-expression
rejection by the parser.

---

## 8. What this does **NOT** prove

1. **No proof.** No `forall` is established here. Finite enumeration can refute;
   it cannot prove. Nothing in this note is a Lean theorem.
2. **No Lean correctness judgement.** No `.lean` file was compiled, no `.olean`
   read, no `#print axioms` run, no `lake build` invoked. This lane only says
   that the literal source text behaves as reported under an independent Python
   reader.
3. **`cap86` is an input, not a result.** The class census uses
   `cap86 t = 25t - 3 + m86 t` from the `.lean` source; `cap86` remains
   BFS-derived evidence from earlier rounds, not a theorem here. An error there
   would move the class-window counts with it.
4. **Windows are finite.** The zero-set claims are pointwise on `t=4..200`
   (with an exact algebraic reading for all integers), and the class checks are
   at `t=4` and `t=5` only. No claim is made about `t>200`, and the general
   family-17/family-18 closure remains open.
5. **The A296 counts are for the uniform transport and three lengths only.**
   `48/172/688` are recomputed for `L=6,8,10` under this particular
   `evOd`/`toBlock`/`MatchAt` transport; no `∀ even L` density law is claimed.
6. **The A299 check is a finite enumeration.** It confirms `2^(L-2)` at
   `L=4,6,8,10,12`, not the Lean proof for arbitrary `L`.
7. **Round141 is four reference words, not all states.** The thresholds
   `15,16,23,16` are for `blank`, `singleBlack(0,0)`, `twoBlack`,
   `twoBlackDiag`; nothing is claimed about an arbitrary state or about the
   universal all-state rank cap (which is already false on `blank`).
8. **No family-18 class census.** `m95` is read and its zero set is recomputed,
   but the published family-18 twelve-clause prefix remains a prefix. This note
   does not claim a full `q=8` class table or any family-18 closure.
9. **Files.** Only `scripts/fam_census_round32.py` and this report were created.
   No `.lean` file, build artifact, or other repository file was touched.
