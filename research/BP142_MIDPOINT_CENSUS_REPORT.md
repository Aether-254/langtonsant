# BP142 — the even-`m` midpoint class `v_N = c`: independent census and an audit of the two BP142 Lean probes

**Status:** numeric evidence and a read-only audit. Nothing in this report invokes,
imports or re-checks Lean except where a gate command is quoted verbatim; no `.lean`
file was edited; no `lake build` was run. **A finite census never proves or refutes a
`∀`** — see §6.

**Deliverables of this sub-task (two new files, nothing else touched):**

| Path | What it is |
| :--- | :--- |
| `scratch-codex/persist-bprime/bp142_midpoint_census.py` | Pure Python 3, stdlib only, deterministic, no file writes. Prints a summary table. |
| `research/BP142_MIDPOINT_CENSUS_REPORT.md` | This report. |

The two files under audit, **not modified**:

* `scratch-codex/persist-bprime/BP142OddMidpointWordProbe.lean` (375 lines)
* `scratch-codex/persist-bprime/BP142EvenMidpointWordSearch.lean` (343 lines)

---

## 1. Method

### 1.1 Provenance of the generator

The port-system generator, the feasibility constraints, the voltage law and the word
semantics are **loaded verbatim** from
`scratch-codex/persist-bprime/bp137_voltage_probe.py` (read and `exec`'d, exactly the
way `bp140_slack_census.py` does it), so this script cannot silently use a different
model from the one the earlier BP140 census used:

`floor_half`, `ceil_half`, `load_of`, `feasible_x`, `reconstruct`, `eval_instance`,
`is_consistent`, `word_census`, `HIGHWAY_STR`.

Conventions (identical to `bp140_slack_census.py`, which is what the task pointed at):

```
x := v_N,   v_E = 2k + m - x,   v_S = x - m,   v_W = 2k - x
load = (N, N+m, N+m, N)          (BP69, D1)
a = k + floor(m/2),  b = k + ceil(m/2),  V = max v,  slack = V - b
k = rightCount north - leftCount east            (BP70)
P = 4N + 2m                                      (D2)
diagDrift m = (m, -m)                            (DiagonalMultipleLanes.lean:37)
```

For **even** `m` the two midpoints collapse: `a = b = c = k + m/2`, so by BP135's
tight criterion (`tight_criterion` / `slack_zero_iff_vN_midpoint`)

```
v_N = c   ⟺   slack = 0 .
```

That equivalence is re-verified exhaustively in a small box by the script's self-test
(3), so "the midpoint class" and "the `slack = 0` class" are used interchangeably below
— they are the same set.

### 1.2 Script self-tests (10 groups / 13 assertions, all PASS before any number is printed)

1. `floor(m/2) + ceil(m/2) = m`; even `m` ⟹ `a = b = c`.
2. `feasible_x` complete against a naive wide scan (BP140's check).
3. `slack = 0 ⟺ on a midpoint`, and `slack = V − b`, brute-forced.
4. `v_N = c ⟹ c + N` even — 0 violations (this is why BP140's
   "even `m`, `b+N` odd, midpoint" cell is structurally empty).
5. odd `m` ⟹ `b = a + 1` (the arithmetic content of BP142's
   `upperMidpoint_eq_lower_add_one`).
6. `stdHighwaySE` at `P = 104` through the loaded generator: consistent,
   drift `(2,−2)`, `k = 3`, `N = 25`, `v = (3,5,1,3)`, `c = 4`, `slack = 1`,
   off-midpoint — i.e. BP135's `standard_base_slack_one` reproduces.
7. Two periods of the same word at `P = 208`: drift `(4,−4)`, `k = 6`, `N = 50`,
   `v_N = 6`, `slack = 2` — i.e. BP141's `w208` reproduces.
8. Load census `(N, N+m, N+m, N)` and `P = 4N + 2m` hold on every consistent diagonal
   word tested.
9. `is_consistent` is **not** vacuous: all 104 rotations of the highway at `P = 104` are
   accepted (104/104).
10. `is_consistent` does reject: the all-white word of period 8 is rejected.

---

## 2. Abstract census: the `v_N = c` class is non-empty and dense

Box: `k = 1..12`, `m = 1..12`, `N = 2..26` (the BP140 box). Every admissible
`x` returned by `feasible_x` is enumerated; no sampling.

| quantity | count |
| :--- | ---: |
| reconstructed port systems | **32 580** |
| … with `m` even | 16 290 |
| **systems with `v_N = c` (i.e. `slack = 0`)** | **630** |
| … word-admissible (`m <= 2k`, BP137 D9) | **477** |
| … campaign-legal (D9 + D10 `m ≤ 2N` + D11 `k+1 ≤ N`) | 477 |
| … with `c + N` even | **630 (all)** |
| `(k,m)` pairs carrying at least one hit | 72 |
| distinct periods `P = 4N+2m` among the hits | 30 |
| smallest period among the hits | **12** |

Hits per drift: `m = 2 → 120`, `4 → 114`, `6 → 108`, `8 → 102`, `10 → 96`, `12 → 90`
(each spread over all twelve `k`). Every hit has `slack = 0` (checked, not assumed:
the script raises if `slack ≠ 0` or if `a ≠ b ≠ c`).

Two structural readings worth recording:

* **`c + N` even is automatic, not an extra hypothesis.** `x = v_N` must have the parity
  of its load `N` (D3), and `x = c`; hence `c + N` is always even. All 630 hits sit in
  the residue class BP141/BP142 care about.
* The only "failed Lean check" reported on hits is `M_LE_MAX` (`m ≤ max v`), and it
  fails exactly on the 153 hits with `m > 2k` (= `630 − 477`), i.e. exactly where BP137's
  D9 fails. It is not a counterexample to any BP-bound; the hits all have `V = c`.

First hits, with the period each one would have to be realised at:

| `k` | `m` | `N` | `x = v_N` | `c` | `v` | `slack` | `P = 4N+2m` | D9 |
| ---: | ---: | ---: | ---: | ---: | :--- | ---: | ---: | :--- |
| 1 | 2 | 2 | 2 | 2 | (2,2,0,0) | 0 | **12** | yes |
| 2 | 2 | 3 | 3 | 3 | (3,3,1,1) | 0 | 16 | yes |
| 1 | 2 | 4 | 2 | 2 | (2,2,0,0) | 0 | 20 | yes |
| 1 | 4 | 3 | 3 | 3 | (3,3,−1,−1) | 0 | 20 | no |
| 3 | 2 | 4 | 4 | 4 | (4,4,2,2) | 0 | 20 | yes |
| 2 | 2 | 5 | 3 | 3 | (3,3,1,1) | 0 | 24 | yes |

**So the abstract tier answers BP140/BP141's open question the easy way: the class is
inhabited.** The whole difficulty is that no `Nat → Bool` word is known to realise any
of the 630 members — which is exactly what §3 tests.

For completeness, the odd-`m` companion (BP142's other claim): 1 295 systems in the box
have `v_N ∈ {a, b}` (⟺ `slack = 0`), 980 of them word-admissible, and **0** of them have
an odd `v_N + N` residue. The residue conjunct of `odd_slack_zero_iff` is therefore
forced arithmetic, as the file claims.

---

## 3. Exhaustive word level: the window is **empty**, not negative

All `2^P` words are tested for **both parities** of `P`, from `P = 2` upward, through
`is_consistent` (the script's own transcription of
`PeriodicWordCore.checkConsistentWord`, self-tested against the certified highway).

### 3.1 The mandated window, `P ≤ 10`

| `P` | words | consistent | consistent diagonal | exempt | `v_N = c`, `m` even | odd-`m` midpoint |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 4 | 0 | 0 | 4 | 0 | 0 |
| 3 | 8 | 0 | 0 | 8 | 0 | 0 |
| 4 | 16 | 0 | 0 | 16 | 0 | 0 |
| 5 | 32 | 0 | 0 | 32 | 0 | 0 |
| 6 | 64 | 0 | 0 | 64 | 0 | 0 |
| 7 | 128 | 0 | 0 | 128 | 0 | 0 |
| 8 | 256 | 0 | 0 | 256 | 0 | 0 |
| 9 | 512 | 0 | 0 | 512 | 0 | 0 |
| 10 | 1024 | 0 | 0 | 1024 | 0 | 0 |
| **total** | **2044** | **0** | **0** | **2044** | **0** | **0** |

*(exempt = not a `ConsistentWord`, or consistent but not diagonal-drift; i.e. words that
cannot enter the class for a reason that has nothing to do with the midpoint.)*

**Answer to the task's question 2: exactly 0 words of period `P ≤ 10` satisfy
`wordDrift = diagDrift m` with `v_N = c`.** But the honest reading is stronger and
weaker at the same time: there are **0 consistent words of any drift** at those periods,
so this is an *empty* search, not a negative one. It carries no information about the
midpoint class; it only says the class cannot be tested below `P = 12` at all
(consistent with `P = 4N + 2m`, `N ≥ 2`, `m ≥ 1` ⟹ `P ≥ 10`).

### 3.2 Extension to `P ≤ 20` (2 097 148 words, ~29 s)

Extended because the smallest abstract hit sits at `P = 12`, inside the reachable range:
still **0 consistent words of any drift, for every `P` from 2 to 20** (2 097 148 words,
2 097 148 exempt). Therefore:

* **every abstract hit with `P = 4N+2m ≤ 20` is refuted at the word level** — there are
  5 such hits ((1,2,2)→`P=12`; (2,2,3)→16; (1,2,4), (1,4,3), (3,2,4)→20) and none of
  them can be realised, because *no* `ConsistentWord` of those periods exists;
* any word-level realisation of the midpoint class must have **`P ≥ 21`**, and since
  `P = 4N + 2m` is even, in fact **`P ≥ 22`**.

This independently agrees with, and strengthens, the campaign's earlier Python note
quoted in the BP142 file header (`BP135_MIDPOINT_WORD_PROBE.md`: 0 consistent `m = 2`
words for `P ≤ 28` over 4 145 116 candidate walks): here it is 0 consistent words of
**any** drift for every `P ≤ 20`, with full coverage of `2^P`.

---

## 4. The standard-highway family — BP142's "Best-of-N", audited

All 104 rotations of `TwoCellDiagonal.stdHighwaySE`, read at `P = 104, 208, 312`
(drifts `m = 2, 4, 6`), with `rotStd s = shift 7+s` in the BP137 indexing
(`stdHighwaySE i = highwayWord[(7+i) % 104]`):

| `P` | `m` | rotations consistent | drift exactly `(m,−m)` | on the midpoint | slack values |
| ---: | ---: | ---: | ---: | ---: | :--- |
| 104 | 2 | 104/104 | 25 | **0** | {1} |
| 208 | 4 | 104/104 | 25 | **0** | {2} |
| 312 | 6 | 104/104 | 25 | **0** | {3} |

BP142's six tabulated instances reproduce **exactly** (`k, N, v_N, c, slack`), so the
file's arithmetic is right. But the table is not what it claims to be:

| `P` | `m` | `s` | `k` | `N` | `v_N` | `c` | `slack` | declared numbers | drift | in the class? |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- | :--- | :--- |
| 104 | 2 | 0 | 3 | 25 | 3 | 4 | 1 | reproduces | (2,−2) | **yes** |
| 104 | 2 | 1 | 3 | 27 | 5 | — | — | reproduces | (2, **+2**) | **NO** |
| 208 | 4 | 0 | 6 | 50 | 6 | 8 | 2 | reproduces | (4,−4) | **yes** |
| 208 | 4 | 1 | 6 | 54 | 10 | — | — | reproduces | (4, **+4**) | **NO** |
| 312 | 6 | 0 | 9 | 75 | 9 | 12 | 3 | reproduces | (6,−6) | **yes** |
| 312 | 6 | 1 | 9 | 81 | 15 | — | — | reproduces | (6, **+6**) | **NO** |

**3 of the 6 "candidates" were never in the class.** Shifting the highway by one phase
flips the sign of the vertical drift, so `rotStd 1` has drift `(m, +m) ≠ diagDrift m` and
`EvenMidpointWordRealised m P (rotStd 1)` is false for a reason that has nothing to do
with the midpoint. And `rotStd 0` is literally `stdHighwaySE` itself: the "Best-of-N"
is **one word read at three periods**, not six candidates. Net: `N = 1` distinct word,
3 in-class instances, all off the midpoint with `slack = m/2 ∈ {1,2,3}` — a clean
re-confirmation of BP139/BP140/BP141, and *no* new evidence about the midpoint class.

---

## 5. Audit of the two BP142 files (read-only)

### 5.1 Source-level scan (current bytes on disk)

`grep -nE 'sorry|axiom|admit|opaque|native_decide|implemented_by|unsafe'` on both files
returns **docstring/comment hits only**. Concretely, for the current bytes:

* occurrences of a literal `sorry` / `admit` in code: **0** in both files;
* custom `axiom` declarations: **0**;
* `opaque`, `native_decide`, `Lean.ofReduceBool`, `implemented_by`, `unsafe`: **0**;
* so the files' trust-base paragraphs are accurate **for the bytes now on disk**.

There is no `#print axioms` target that is *declared* `axiom` — both files print only
ordinary theorems. §5.2 is about what an earlier revision of them looked like.

### 5.2 What the round-22 gate logs record (the revision the task describes)

Logs: `research/gate-logs-2026-12-09-round22/`.

**`BP142OddMidpointWordProbe.lean`** — `EXIT=1`, wall 37 s, `errors=3`,
`mem_errors=0`, `sorryAx=1`, 16 print targets, 4 axiom-free:

* all three errors at `:165:19`/`:165:9`, inside `odd_slack_ne_zero_of_below_or_above`
  (line 157), on
  `have hupper := upperMidpoint_eq_lower_add_one (m := m) (P := P) (w := w) hmodd`:
  *"don't know how to synthesize implicit argument `w`"*, *"… `P`"*, and *"failed to
  infer `have` declaration type"* — the elaborator was left with
  `@upperMidpoint_eq_lower_add_one m ?m.26 ?m.27 hmodd`, i.e. two unsolved holes for a
  `private` helper whose binders `{P}`/`{w}` are not determined by the call;
* **polluted declaration (exactly one):**
  `LangtonsAnt.BP142.odd_slack_ne_zero_of_below_or_above` →
  `[propext, sorryAx, Classical.choice, Quot.sound]`;
* every other target was clean, including `odd_slack_zero_iff` and
  `odd_slack_ne_zero_off_midpoint` (`[propext, Classical.choice, Quot.sound]`) and the
  six censuses.

**`BP142EvenMidpointWordSearch.lean`** — `EXIT=1`, wall 117 s, `errors=9`,
`mem_errors=8`, `sorryAx=2`, 15 print targets, **0 axiom-free**:

* 1 genuine type error at `:281:61`, in `checkNoMidpoint_of_blocks`:
  `Nat.lt_of_le_of_lt hsize hlt` was applied with `hsize : 2^P ≤ width * blocks` and
  `hlt : c < 2^P`, producing the goal `width * blocks < ?m` — the inequality chain is in
  the wrong order (the intended step is `hlt.trans_le hsize`);
* 8 × `(kernel) excessive memory consumption detected`, at the `decide` leaves of that
  revision — log line numbers `296, 310, 314, 317, 321, 328, 334, 344` (the logged
  revision numbered `no_midpoint_P8` around 290, the eight `P = 12` block scans after it,
  and the candidate censuses last). Under `set_option maxRecDepth 1000000` and
  `maxHeartbeats 0`, `decide` on `checkNoMidpoint 2 P` unfolds
  `checkConsistentWord`/`priorPhases` over `2^P` words, and `decide` on
  `tailVoltageSlack … stdHighwaySE` unfolds `windingNumber`/`turnVoltage` filter chains
  over 104–312 phases; the kernel normal forms exceed the `-M1536` cap. Which leaves died
  is visible in the axiom report: `no_midpoint_P8` came out clean
  (`[propext, Quot.sound]`), while the block scans and the three candidate censuses did
  not;
* **polluted declarations (six):**

  | declaration | `#print axioms` in the log |
  | :--- | :--- |
  | `checkNoMidpoint_of_blocks` | `[propext, sorryAx, Quot.sound]` |
  | `b142_master` | `[sorryAx, LangtonsAnt.BP142.b142_master]` |
  | `no_midpoint_P12` | `[LangtonsAnt.BP142.no_midpoint_P12]` |
  | `candidate_104_off_midpoint` | `[propext, Classical.choice, Quot.sound, LangtonsAnt.BP142.candidate_104_off_midpoint]` |
  | `candidate_208_off_midpoint` | same shape (self-dependent axiom) |
  | `candidate_208_slack` | same shape (self-dependent axiom) |

  The four "self-axiom" entries are the signature of a declaration whose kernel check
  never completed: Lean re-adds it as a *constant without a value*, so the theorem name
  becomes an axiom. Nothing in the archive imports them, so the pollution stopped there.

### 5.3 Re-gate of the current bytes: **both files now pass**

Same command as `scripts/gate_one.sh` (no `-o`, so nothing was written into the repo;
verified: `lean File.lean` without `-o` produces no `.olean`). Bytes audited — these are
the exact revisions the table below refers to, and both were revised *after* the round-22
logs (see the note after the table):

| file | size | mtime (+08:00) | `sha256` (first 16) |
| :--- | ---: | :--- | :--- |
| `BP142OddMidpointWordProbe.lean` | 16 456 B | 22:41:48 | `efe5aa2c9d82abfb` |
| `BP142EvenMidpointWordSearch.lean` | 16 013 B | 22:51:24 | `227b7236a2f4b751` |

Gate result for exactly those bytes:

| file | EXIT | wall | errors | memory errors | `sorryAx` | print targets | axiom-free |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `BP142OddMidpointWordProbe.lean` | **0** | 28 s | 0 | 0 | **absent** | 16 | 4 |
| `BP142EvenMidpointWordSearch.lean` | **0** | 18 s | 0 | 0 | **absent** | 13 | 0 |

Axiom sets are only `[propext]`, `[propext, Quot.sound]`,
`[propext, Classical.choice, Quot.sound]` and `none`.

**Note the mtimes, because they are the whole story:** the Odd log is 22:40:36 and the
Odd source 22:41:48; the Even log is 22:42:33 and the Even source 22:51:24 (and a
zero-byte Even log at 22:50:58). **Both files were revised after they failed** — the Even
source was rewritten again at 22:51:24 *while this audit was reading it* (§5.3's table is
a snapshot of the hashed bytes; re-gate if the file moves again). The
current Even revision has dropped the eight `P = 12` block scans and the
`no_midpoint_P12` theorem entirely, and reduced `b142_master` from 9 to 7 conjuncts.
So the revisions the round-22 logs convicted are **not on disk**, exactly the failure
mode the campaign recorded for `BP137LaneMultiplicity` in round 20. This is a record
correction, not a defence: the workspace is currently *clean* and the deliverable's
content is what must now be judged.

### 5.4 One paragraph: why they failed, and what a correct replacement must prove

They failed for two different reasons, neither of which is a false statement.
The Odd file failed on an **elaboration** defect: a `private` helper
`upperMidpoint_eq_lower_add_one` whose implicit binders `{P} {w}` cannot be inferred at
the call site, so the enclosing `have` had no type, so `odd_slack_ne_zero_of_below_or_above`
was elaborated without a proof and received `sorryAx`. The Even file failed on a
**resource and ordering** defect: an inequality chain with the operands the wrong way
round (`Nat.lt_of_le_of_lt hsize hlt`) inside the block-assembly lemma, and, more
importantly, `decide` obligations whose kernel reduction cost grows as `2^P` words ×
`priorPhases` and as the full 104–312-phase `windingNumber`/`turnVoltage` filter chains,
which the `-M1536` kernel cap refuses — after which Lean recorded those theorems as
axioms rather than proofs. A correct replacement has to do three things the present file
does not: (i) **prove the arithmetic direction by induction or `omega`, not by `decide`
on `2^P`**, or move the enumeration out of the kernel and check a small certificate
(the `2^P` scan is the wrong algorithm: it costs the kernel more than it costs the CPU
— `bp137`/`bp135` do the same scan in Python in milliseconds); (ii) for anything called
a *candidate*, first establish `wordDrift P w = diagDrift m`, because 3 of the 6 tabulated
instances are not in the class at all and one of the remaining three is the same word
three times; and (iii) either exhibit a concrete `Nat → Bool` word with a kernel-checked
census (`ConsistentWord P w`, `wordDrift P w = diagDrift m`, `m % 2 = 0`,
`v_N = k + m/2`) — the only way to *realise* the class, as BP141 did for the
off-midpoint `slack = 2` point with the 208-word — or prove a **structural** invariant
excluding the class for **all** `P`; a bounded `decide` can never do the second, and at
`P ≤ 20` it is provably vacuous anyway (§3.2), because the consistent-word set is empty
there.

### 5.5 What the surviving content is actually worth

* **Genuine and unconditional:** `midpoint_north_voltage_iff_layer_balance`
  (`BP142EvenMidpointWordSearch.lean:118`) — for *every* `m P w`,
  `v_N = k + m/2 ⟺ leftCount east = leftCount north + m/2`. It is a one-line `omega`
  restatement of `v_N = r_N − l_N`, `k = r_N − l_E`, so it **renames** the open
  question (to "the east/north black-turn balance equals `m/2`") without reducing it.
  The parity corollary `layer_balance_parity_necessary` (`:140`) is a real, cheap
  necessity condition: `N − k ≡ m/2 (mod 2)`.
* **True but vacuous:** `no_midpoint_P8` (`:266`). There is no `ConsistentWord` of
  period 8 at all (§3.1), so `¬∃ w, EvenMidpointWord 2 8 w` holds because the word class
  is empty, not because of anything about midpoints. The current header does say this
  ("`P = 8` is the kernel-proof instance of that emptiness"), which is honest, but the
  theorem must not be counted as evidence about the midpoint class.
* **Not odd-specific:** in `odd_slack_zero_iff` (`:108`) and
  `odd_slack_ne_zero_off_midpoint` (`:141`) the oddness hypothesis is bound as
  `_hmodd` and **never used**; both theorems are BP135's
  `slack_zero_iff_vN_midpoint` plus the (automatic, §2) residue, valid for all `m`.
  Only `odd_slack_ne_zero_of_below_or_above` (`:157`) uses it, for `b = a + 1`. So
  "the odd-`m` midpoint class is fully characterised" overstates what is proved: the
  characterisation is BP135's, and the odd-specific part is the single step
  `b − a = 1`.
* **No content by construction:** `OddMidpointWordOpen` / `MidpointWordStillOpen`
  (`:337`, `:343`) are *definitions* of `Prop`s, and `midpoint_word_open_or_refuted` is
  `Classical.em`. The file says so itself; it is bookkeeping, not progress.
* **Net verdict on BP142:** both files **currently pass the hard gate and are
  axiom-clean**, but they do **not** move the open word-level point. The real state of
  the B′ chain after this round is the one BP139/BP140/BP141 already recorded: the
  abstract midpoint class is inhabited and the abstract off-midpoint minimum 2 is
  attained by a real word, while the **word-level midpoint class (`slack = 0`) is
  neither realised nor refuted** — and, per §3, it is not even *testable* below
  `P = 21`.

---

## 6. What this does NOT establish

* **A finite census never proves or refutes a `∀`.** The 630 hits are abstract integer
  port systems; the census says nothing about whether any of them is realised by a
  `Nat → Bool` word, and says nothing about `k > 12`, `m > 12`, `N > 26`.
* The word-level zero (§3) is a statement about the **searched range only**. It does
  **not** refute `EvenMidpointWordOpen`; an empty search is the weakest possible
  evidence. Conversely, nothing here realises the class either.
* The claim "any realisation has `P ≥ 22`" is conditional on the exhaustive scan of
  `2 097 148` words being correct and on `is_consistent` being a faithful transcription
  of `checkConsistentWord`. It is strongly self-tested (§1.2: the highway is accepted,
  all 104 rotations accepted, the all-white word rejected, `P = 4N+2m` and the load
  census hold on every accepted diagonal word) and it agrees with the campaign's earlier
  independent probe, but it is still *my* transcription, not the Lean kernel.
* **`slack = 0 ⟺ v_N = c` for even `m`** is used as an identity because BP135 proves it
  and my self-test re-checks it in a small box; this report does not re-prove it.
* No statement is made about the Lean kernel beyond the two gate runs quoted in §5.3,
  and nothing here certifies the *odd-*`m` midpoint class at word level (0 odd-midpoint
  words were found in the searched range, for the same empty-window reason).
* The `M_LE_MAX` failures on 153 hits are a D9 artifact (`m > 2k`), **not** a
  counterexample to `m ≤ max v` inside the Lean domain; and no BP131/BP135 bound is
  contradicted by any hit (`V = c ≥ b` in every case, with `slack = 0` exactly).
* Nothing in this report changes the trust base of the Lean development: it adds no
  axiom, no `native_decide`, and no theorem.

---

## 7. Reproduce, and runtime

```bash
cd /root/langtonsant
python3 -B scratch-codex/persist-bprime/bp142_midpoint_census.py            # mandated: P <= 10
python3 -B scratch-codex/persist-bprime/bp142_midpoint_census.py --pcap 20  # extension: P <= 20
```

`-B` is mandatory (no `__pycache__`, no `.pyc` in `persist-bprime`); the script itself
writes nothing to disk. Runtime on this host (2026-12-09, load average ≈ 8):

| run | words enumerated | runtime |
| :--- | ---: | ---: |
| default (`--pcap 10`, mandated) | 2 044 | **6.1 – 7.6 s** (six runs; 13 s once under heavy host load) |
| `--pcap 20` (extension) | 2 097 148 | **29.3 s** |

Both runs `EXIT=0` with all 13 assertions PASS. For reference, the gate runs of §5.3 took
28 s (Odd) and 18 s (Even) with `lean -M1536 -DwarningAsError=true`, and wrote nothing
into the tree.

One hygiene observation for the Lead, not caused by this sub-task: a stale
`scratch-codex/persist-bprime/__pycache__/` exists with three `.pyc` files
(`bp135_midpoint_word_probe` 20:05, `bp141_span_six_m_small_probe` 21:25,
`bp142_span_six_strong_prune` 22:57). This script was always run with `python3 -B` and
created none of them; they belong to other probes. They were left in place rather than
deleted, because deleting other agents' files is outside this sub-task's two-file
ownership — but they should be swept, per the standing `no .pyc in persist-bprime` rule.
Also: the pre-existing stale `BP142EvenMidpointWordSearch.olean` (411 832 B, 22:49, from
the failing revision) was replaced at 22:53:47 by a 204 344 B olean of the current source
— by another process' gate run, not by this audit (this audit passed no `-o`).

---

## 8. Numbers at a glance

| quantity | value |
| :--- | :--- |
| generator family box | `k = 1..12`, `m = 1..12`, `N = 2..26` |
| reconstructed systems | **32 580** (16 290 with `m` even) |
| **systems with `v_N = c` (= `slack = 0`)** | **630** |
| word-admissible subset (`m ≤ 2k`) | **477** |
| campaign-legal subset (D9+D10+D11) | 477 |
| hits with `c + N` even | **630 (all)** |
| minimal hit | `k=1, m=2, N=2`, `v=(2,2,0,0)`, needs `P = 12` |
| odd-`m` midpoint systems (`v_N ∈ {a,b}`) | 1 295 (980 word-admissible, 0 bad residue) |
| words enumerated, `P ≤ 10` | **2 044** |
| **exempt words** at `P ≤ 10` (not consistent, or not diagonal) | **2 044 (all)** |
| consistent words, any drift, `P ≤ 10` | **0** |
| **words with `wordDrift = diagDrift m` and `v_N = c`, `P ≤ 10`** | **0** (empty class, not a negative) |
| words enumerated, `P ≤ 20` | 2 097 148 |
| consistent words, any drift, `P ≤ 20` | **0** |
| abstract hits refuted by that window | **5** (all hits with `P ≤ 20`) |
| highway rotations in class / on midpoint, `P = 104, 208, 312` | 25/0, 25/0, 25/0 (slack exactly 1, 2, 3) |
| highway words realised at `v_N = c` | **0** |
| BP142's six declared numbers | reproduce **exactly** |
| BP142's six "candidates" actually in the class | **3 / 6** (`rotStd 1` has drift `(m,+m)`) |
| BP142 files' current gate status | **both `EXIT=0`, 0 errors, 0 memory errors, no `sorryAx`** |
