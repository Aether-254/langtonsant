# BP143 / round 24 — census of the tree's own `ConsistentWord`, `P = 6 … 26`

**Lane F10 (probe + data).** Read-only wrt every `.lean` file: no `.lean` was created, edited or
imported, no `lake build` was run, `SingleBlackEarly`/`SingleBlackFull` were not touched. The only
files written are this report, `research/ROUND24_DAYTONA_DIGEST.md`, and one script.

| Path | What it is |
| :--- | :--- |
| `scripts/bp143_census.py` | Python 3, stdlib only, deterministic. Exhaustive `2^P` scan of `checkConsistentWord` for `P = 6…26`, plus the `EvenMidpointWord` scan. Self-tests before any number is printed. |
| `research/BP143_CONSISTENCY_CENSUS_ROUND24.md` | This report. |

**Bottom line.** **0 consistent words in all 134,217,664 words of periods `6 … 26`.** With
`P = 2, 4` also empty and all odd `P` impossible (`ConsistentWord.even`, kernel), there is
**no `ConsistentWord P w` for any `P ≤ 26`**. The campaign's `P ≥ 21` lower bound therefore
becomes **`P ≥ 27`, i.e. `P ≥ 28`** since consistency forces `P` even. Consequently **every**
`¬ ∃ w, EvenMidpointWord m P w` with `P ≤ 26` is vacuous, whatever `m` is — the B′ midpoint class
cannot be given *negative* word-level evidence anywhere below `P = 28`.

---

## 1. The definition, and what it actually says

Quoted from the tree (line numbers as of this read):

| `PeriodicWordCore.lean` | definition |
| :--- | :--- |
| `:6` | `wordTrace w 0 = ((0,0), .north)`, `wordTrace w (n+1) = (move p (turn (w n) d), turn (w n) d)` for `(p,d) = wordTrace w n` |
| `:11`, `:13` | `wordPos w n = (wordTrace w n).1`, `wordDrift P w = wordPos w P` |
| `:18` | `priorShift v p q = if v.1 = 0 then (p.2-q.2)/v.2 else (p.1-q.1)/v.1` |
| `:22` | `EarlierPhase a v i j := (j < i ∧ a j = a i) ∨ ∃ t : Nat, 0 < t ∧ a j = a i + t•v` |
| `:68` | `priorPhases P w i = (List.range P).filter (checkEarlierPhase (wordPos w) (wordDrift P w) i)` |
| `:71` | `ConsistentWord P w := (wordTrace w P).2 = .north ∧ wordDrift P w ≠ (0,0) ∧ ∀ i < P, w i = decide ((priorPhases P w i).length % 2 = 1)` |
| `:75`, `:79` | `checkConsistentWord` is the same test as a `Bool`; `checkConsistentWord_iff : checkConsistentWord P w = true ↔ ConsistentWord P w` (**kernel**, `simp`) |

Reading it in ant terms: `w i` is the colour the ant reads at step `i` (`true` = black → left turn,
`false` = white → right turn), `wordPos w i` is the cell it stands on, and `priorPhases P w i` is the
set of phases `j < P` that occupy that same cell **strictly earlier on the two-sided infinite
periodic path** (`j < i` with the same cell, or `j` sitting `t > 0` whole periods ahead so that
phase `j` at period `−t` is the same cell). So the third conjunct is exactly

> *the colour read at phase `i` equals the parity of the number of earlier visits to that cell.*

That is self-consistency of a genuine periodic ant orbit: a cell's colour is the parity of how often
it has been flipped, and the walk must be consistent with the colouring it induces. The other two
conjuncts say the period returns the heading to north and transports the ant (`drift ≠ 0`).

Kernel corollaries used below: `ConsistentWord.even` (`P % 2 = 0`) and `no_consistent_word_odd`.
The mechanism is elementary: each step turns `±90°`, so the final heading is north only if the total
turn is `≡ 0 (mod 4)`, hence `P ≡ 0 (mod 2)`. Also `wordPos_bounds` gives `|v.x|, |v.y| ≤ P`.

## 2. Method: full `2^P` enumeration, and why it is exhaustive

`PeriodicWordEnumeration.lean:19` proves `checkNoWords_sound`: if the scan over the `2^P` bit-masks
passes, then **no** `Nat → Bool` word is consistent. The reduction from "all functions `Nat → Bool`"
to "the `2^P` masks" is therefore a **kernel theorem**, not an assumption of this census; the census
supplies only the per-mask decision.

Per mask `c`, `w i = bit i of c`, and the decision was made with:

1. `check_consistent_literal` — a literal, transparent transcription of `priorPhases` /
   `checkConsistentWord` (O(P²), Euclidean `Int` division as in `Init/Data/Int/DivMod/Basic.lean`,
   where `Div Int` is `Int.ediv`).
2. `colour_law` — the O(P²)-with-early-exit class/rank form used for the sweep. With `v ≠ 0`, group
   the phases of one period by **coset** of `ℤ·v` (canonical representative: divide out `t` in the
   nonzero coordinate, i.e. base `= p − t·v` with `base.x ∈ [0,|v.x|)` when `v.x ≠ 0`), order each
   coset by the period parameter `t` descending with ties broken by phase index ascending. Then
   `|priorPhases P w i|` is exactly the 0-based rank of `i` in its coset, so consistency is
   `w i = (rank_i odd)` for all `i < P`.

Two details worth recording, because both were real bugs caught by the self-tests:

* the coset, not the parallel line, is what `∃ t : Nat` quantifies over. Keying only by the cross
  product `x·v.y − y·v.x` merges lattice points that are **not** integer multiples of `v` apart
  (found at `P = 14`, `w = 10922`, `v = (7,7)`); the canonical coset representative fixes it.
* the walk must index *phases* `p_0 … p_{P−1}`, not the positions `p_1 … p_P` emitted by the step
  loop; an off-by-one made every word fail phase `0`.

Division convention: `priorShift` is evaluated with Lean's Euclidean `/`. The Boolean value of
`EarlierPhase` is in fact independent of the convention (Euclidean / truncating / floor): a point
equality `a j = a i + t•v` can only hold for an exact quotient, where all three agree, and for
non-exact quotients the `t > 0` test has the same truth value in all three (it is `false` in each).
The self-test checks Lean's own documented examples and the Euclidean remainder range.

Self-tests: **153/153 PASS** before the census prints anything. The load-bearing ones:

| test | result |
| :--- | :--- |
| `Int` division vs Lean's docstring examples, `ediv` remainder range | PASS |
| literal checker: 0 of 256 / 512 / 1024 at `P = 8 / 9 / 10` (the kernel-`#eval` figures in `CAMPAIGN_STATE.md`) | PASS |
| rank form `==` literal form, **exhaustively all `2^P`** words, `P = 6 … 14` | 0 mismatches |
| byte-table walk `==` `wordTrace`, all words `P = 6 … 12` | 0 bad |
| all 104 rotations of `highwayWord` consistent (literal) and accepted by the rank form | PASS |
| rank `==` literal on 2000 random heading-north candidates, `P = 20, 22, 24, 26` | 0 mismatches |
| rank `==` literal on 93 near-consistent `P = 104` words (highway + 1–3 bit flips) | 0 mismatches |
| rank `==` literal on **all 1504** `P = 20` words surviving the first 8 colour-law phases, comparing the *failing phase index* | 0 mismatches |

Speed: byte-level transition tables (8 steps per lookup), 4 worker processes, 414 s wall for the whole
table. The `P = 26` row alone is 280 s; `P = 24` is 75 s. No `numpy`, no compiled helper.

## 3. The census

`words = 2^P`; `candidates` = words whose final heading is north and whose drift is nonzero (the two
geometric conjuncts); `consistent` = words passing the full predicate. Odd `P` are enumerated in full
too — they return 0 candidates because the heading-north condition already forces `P` even.

| `P` | words | candidates | consistent | first consistent word | wall time (s) |
| ---: | ---: | ---: | ---: | :--- | ---: |
| 6 | 64 | 32 | 0 | — | 0.00 |
| 7 | 128 | 0 | 0 | — | 0.00 |
| 8 | 256 | 110 | 0 | — | 0.00 |
| 9 | 512 | 0 | 0 | — | 0.00 |
| 10 | 1,024 | 512 | 0 | — | 0.01 |
| 11 | 2,048 | 0 | 0 | — | 0.00 |
| 12 | 4,096 | 1,848 | 0 | — | 0.02 |
| 13 | 8,192 | 0 | 0 | — | 0.01 |
| 14 | 16,384 | 8,192 | 0 | — | 0.12 |
| 15 | 32,768 | 0 | 0 | — | 0.03 |
| 16 | 65,536 | 30,318 | 0 | — | 0.48 |
| 17 | 131,072 | 0 | 0 | — | 0.17 |
| 18 | 262,144 | 131,072 | 0 | — | 2.06 |
| 19 | 524,288 | 0 | 0 | — | 0.73 |
| 20 | 1,048,576 | 492,536 | 0 | — | 7.99 |
| 21 | 2,097,152 | 0 | 0 | — | 1.44 |
| 22 | 4,194,304 | 2,097,152 | 0 | — | 19.00 |
| 23 | 8,388,608 | 0 | 0 | — | 4.88 |
| 24 | 16,777,216 | 7,961,720 | 0 | — | 74.84 |
| 25 | 33,554,432 | 0 | 0 | — | 22.50 |
| 26 | 67,108,864 | 33,554,432 | 0 | — | 279.85 |
| **Σ** | **134,217,664** | **44,277,924** | **0** | — | **414** |

`P = 2` (4 words, 2 candidates) and `P = 4` (16 words, 6 candidates) were also scanned: 0 consistent.
`P = 0` fails `drift ≠ 0` outright. So the zero covers `P = 0 … 26`.

**Why the zeros are not an artefact of an early filter.** The colour law rejects half of the
geometric candidates at phase `0`, half of the rest at phase `1`, and so on; the last candidates die
in the tail. At `P = 26`, 3,298 words survive the first 13 phases and none survives all 26:

| `P` | candidates | pass phases `0…k−1` for `k = 1,2,3,4,5,6,7,8` | pass first 13 |
| ---: | ---: | :--- | ---: |
| 20 | 492,536 | 246,268 / 122,238 / 60,244 / 28,975 / 13,799 / 6,619 / 3,135 / 1,504 | 54 |
| 22 | 2,097,152 | 1,048,576 / 523,924 / 258,955 / 126,592 / 62,015 / 30,807 / 15,128 / 7,371 | 191 |
| 24 | 7,961,720 | 3,980,860 / 1,979,972 / 979,739 / 476,899 / 230,153 / 111,197 / 53,387 / 25,968 | 725 |
| 26 | 33,554,432 | 16,777,216 / 8,396,536 / 4,168,670 / 2,053,389 / 1,014,317 / 506,670 / 251,235 / 123,592 | 3,298 |

The decay is a near-perfect halving far into the period, so the zero is decided by the late phases,
not by geometry. (This also means a "random 1/2 per phase" heuristic would predict `O(1)` survivors
per period; the observed tails die faster than that, which is why 21 consecutive periods are empty.)

## 4. Which drift classes are covered, and why

**Every realizable one.** The scan ranges over all `2^P` words, and `v = wordDrift P w` is determined
by the word, so the drift coverage is complete by construction — there is no drift bound, box, or
DFS pruning in the census. `wordPos_bounds` (kernel) gives the outer range `|v.x|, |v.y| ≤ P`.

That said, the *realized* drift set is much smaller than the box and is not a box: it is
`P`-dependent and has holes. Exact counts/ranges (full histograms recorded at `P ≤ 18`):

| `P` | distinct drifts | `v.x` range | `v.y` range | `(2,−2)` realized? |
| ---: | ---: | :--- | :--- | :--- |
| 4 | 5 | [−2, 2] | [0, 2] | no |
| 6 | 12 | [−3, 3] | [−1, 3] | no |
| 8 | 19 | [−4, 4] | [−2, 4] | **yes** |
| 10 | 30 | [−5, 5] | [−3, 5] | no |
| 12 | 41 | [−6, 6] | [−4, 6] | **yes** |
| 14 | 56 | [−7, 7] | [−5, 7] | no |
| 16 | 71 | [−8, 8] | [−6, 8] | **yes** |
| 18 | 90 | [−9, 9] | [−7, 9] | no |

For `P ≥ 20` the histogram was switched off to keep the run inside the time budget; the coverage is
still complete, only the per-drift bookkeeping was not printed. The realized set has holes: the
diagonal drift `(2,−2)` — the one the Daytona SAT box fixes — is realizable at heading north at
`P = 8, 12, 16` but **not** at `P = 4, 6, 10, 14, 18`, so "cover the diagonal class" and "cover every
word" are genuinely different requirements.

## 5. The even-midpoint predicate at the first consistent `P`

`EvenMidpointWord m P w` (`scratch-codex/persist-bprime/BP142EvenMidpointWordSearch.lean:224`) is

```
ConsistentWord P w ∧ wordDrift P w = diagDrift m ∧ m % 2 = 0 ∧
  turnVoltage P w .north = windingNumber P w + ((m / 2 : Nat) : Int)
```

so it **conjoins** `ConsistentWord P w`. Since no `P ≤ 26` carries a consistent word, there is no
period in the requested envelope at which the predicate can be tested non-vacuously: for every `m`
and every `P ≤ 26` the predicate is false because its first conjunct is. This is the BP142 `P = 8`
vacuity finding, extended from `P = 8` to **the whole envelope**.

**Reference point outside the envelope.** The certified consistent diagonal words available in the
tree are the 104 rotations of `highwayWord` at `P = 104` (BP142 also reads its `P = 208/312` doubles).
Evaluating the predicate on those 104 rotations (numeric, over those words only — *not* a scan of all
`2^104` words):

| drift | `m` even? | rotations | `k` | `v_N` | target `k + m/2` | on the midpoint |
| :--- | :--- | ---: | ---: | ---: | ---: | :--- |
| `(2,−2)` | yes, `m = 2` | 25 | 3 | 3 | 4 | **no** |
| `(2,2)` | no (`diagDrift` needs sign `−`) | 27 | — | — | — | — |
| `(−2,−2)` | no | 25 | — | — | — | — |
| `(−2,2)` | no | 27 | — | — | — | — |

So among the certified words there is no even-midpoint word, and the 25 that do sit on a positive even
diagonal are all one unit **off** the midpoint (`v_N = 3` vs `k + m/2 = 4`, i.e. slack `1`). This
reproduces, independently and with a different checker, the BP135/BP142 census numbers
(25 in the `m = 2` class, 0 on the midpoint, slack `{1}`) and agrees with the tree's
`standard_base_slack_one` / `standard_vN_off_midpoint`.

## 6. What changes for the campaign

1. **`P ≥ 21` → `P ≥ 27` (so `P ≥ 28`).** The vacuity window of every `¬ ∃ w, EvenMidpointWord m P w`
   now extends to `P ≤ 26`. No B′ midpoint claim below `P = 28` can be more than a vacuously true
   `¬∃`; the honest reading of any such lemma is "the hypothesis is unsatisfiable", not "the midpoint
   class is empty".
2. **The empty region is drift-blind, not diagonal-only.** BP135's `P ≤ 28` statement was about
   diagonal drift (a drift-constrained DFS); this census is stronger in drift scope (`0` for *all*
   realizable drifts) but only reaches `P = 26`, and is a full `2^P` enumeration rather than a pruned
   DFS. The two are complementary: they overlap on `P ≤ 26` and agree.
3. **Nothing here says consistency never happens.** The 104-step highway is consistent and kernel
   certified; the first *known* consistent word sits at `P = 104`. The census bounds nothing above
   `P = 26`: `P = 28` and every larger even period are unexamined. (`P = 28` would cost roughly
   `4 ×` the `P = 26` run, ≈ 19 min on this host.)
4. **The zero is not a one-constraint artefact.** `3,298` words at `P = 26` pass the first 13 phase
   constraints and still all fail; the emptiness is decided in the tail, not by the first read.

## 7. Machine-verified vs. numeric — the exact trust boundary

| statement | status |
| :--- | :--- |
| `checkConsistentWord P w = true ↔ ConsistentWord P w` (`checkConsistentWord_iff`) | **kernel** `[K]`, `simp` |
| `ConsistentWord P w → P % 2 = 0`; odd `P` has none (`ConsistentWord.even`, `no_consistent_word_odd`) | **kernel** `[K]` |
| the `2^P`-mask scan decides `∀ w : Nat → Bool` (`checkNoWords_sound`, `encodedWord_encodeWord`) | **kernel** `[K]` |
| `highwayWord` accepted by `checkTrace` (`highwayWord_check`, `decide +kernel`), `HighwayFrom … 104 (−2,−2)`, `highwaySeed_minimal_read_period` | **kernel** `[K]` |
| **0 of 256 / 512 / 1024 at `P = 8 / 9 / 10`** | `#eval` at the kernel, reported in `CAMPAIGN_STATE.md`; reproduced here by an independent scan |
| **0 consistent words at `P = 6 … 26`** (134,217,664 words) | **exhaustive computation outside the kernel** — numeric evidence, with the mirror validated by 153 self-tests (exhaustive vs. the literal checker at `P ≤ 14`, sampled at `20/22/24/26`, all 1504 hard `P = 20` words, 93 near-consistent `P = 104` words, and the 104 highway rotations) |
| 0 consistent words at `P = 2, 4` | same status (scanned, 4 and 16 words) |
| the `P = 104` midpoint table in §5 | numeric, over the 104 rotations only |

Why the census is not a kernel proof of its own headline: deciding `checkConsistentWord` for all
`2^26` words inside the kernel is exactly the kind of evaluation that `S83SpanSixEmptyEnvelope`
found exceeds the `-M1536` budget at `2^18` (a 4096-word block OOMs). So the honest claim is:

> **modulo trusting the Python mirror to agree with `checkConsistentWord` on every one of the
> 134,217,664 masks** (and the tests above say it agrees everywhere they look), there is no
> `ConsistentWord` of period `≤ 26`.

That is a finite, reproducible computation, not a `theorem` in the tree, and it must not be cited as
one. Conversely it is not "sampling": every word of every period in the range was decided.

## 8. Reproduction

```bash
cd /root/langtonsant
python3 scripts/bp143_census.py                  # full P = 6..26, 4 workers, ~7 min
python3 scripts/bp143_census.py --pmax 20        # quick run
python3 scripts/bp143_census.py --pmin 24 --pmax 26 --workers 4 --json
```

The script prints the self-test log, the census table, the first-violating-phase histogram, the
phase-survival profile, the drift coverage, and the `P = 104` midpoint reference. Timings in §3 are
wall-clock on 4 vCPU (AMD EPYC, Python 3.14); the `P = 26` row is the only expensive one.
