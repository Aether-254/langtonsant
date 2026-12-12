# Preprint v11 — Appendix R, delta 9: round 36's settlement

**Lane:** F10, round 37 (paper / delta). **Owned file:** this one, created. **No other file touched, renamed, edited, compiled or run** — no `.lean` written, no `.olean` read, no `lake build`, no gate tool executed, no census script executed, no `git` write. **Snapshot:** `2026-12-10 17:58 +08:00`. **The disk moved while this was written**: `research/CAMPAIGN_STATE.md` was first read at **7,361 lines** and at the snapshot is **7,454 lines / md5 `919295b828b935e73641a55e19c22154`** (mtime `17:56`) — the +93 lines are the round-36 closeout appended at `:7363`–`:7454`, an **append**, so every citation below was taken from the post-append bytes. (I took the line count at first read and **not** a digest: that is a measurement I cannot reconstruct, and it is recorded as such rather than backfilled.)

**Predecessor:** `research/PREPRINT_V11_DELTA_V8.md` — 391 ls, 65,684 B, md5 `a9a55db0deadcab34c421420e6f4fbe4`, re-measured this wake; it reproduces the round-36 record's own cell at `research/CAMPAIGN_STATE.md:7197` exactly. Its skeleton, scope tags, `LICENSES`/`DOES-NOT-LICENSE` pairing and Σ discipline are carried forward **in shape**; its round-36 §7 was an IN-FLIGHT table and is superseded here by §2.

**Verbs used:** `wc`, `stat`, `md5sum`, `grep`, `sed`, `ls`, `find`, `date`, `sort`, `uniq`, and **one** `python3` heredoc that parsed two already-measured log files with a regular expression and summed integers (it opened no repository source, imported nothing, and is disclosed so no cell is unattributable).

**What this is.** Round 36's **ten lanes** — **five gated `.lean` modules**, **two tools**, **one census**, **one paper artifact** — each accepted module with the quartet *what the kernel proves / what that licenses / what it does not license / its axiom profile*, plus the three things a reader cannot reconstruct from the modules: the **two LEAD_MICROFIXes** (§3), the **three Lead errors** round 36 confirmed (§4), and the **refusal of the Σ** (§5), which is this document's main structural claim.

**What this is not.** Not a release: **nothing was published this round**. `v0.3.1` is **deferred**, Concept DOI `10.5281/zenodo.24973140` and version DOI `10.5281/zenodo.25035696` are **unchanged**, no GitHub Release and no Zenodo record were created (`research/CAMPAIGN_STATE.md:7428`–`:7430`). **No family is proved** (§2 L4, L5; §7). **No front closes in the family sense.** And — new this round — **`A309` is REJECTED and its numbers are not quotable anywhere** (§1.2, §2 L9).

---

## 0. Reading guide

### 0.1 Scope tags (unchanged since delta 1 §0.1)

`[K]` kernel theorem · `[K0]` kernel, axiom-free · `[KD]` kernel whose content is a finite `decide` · `[O]` open `def … : Prop` · `[E]` external computation, outside the kernel · `[?]` self-reported with no archived log · `[N]` no artifact · **`[R]` rejected** (a file that exists and did not pass the gate) · **`[M]` missing** (no file). `def : Prop` is never a theorem.

Round 36's five accepted modules declare **7 real `def : Prop`** — 5 bare (`a308_honesty_boundary` `A308:144`; `r146_blank_unbounded_open` `Round146:293`; `caseI101_table_extrapolation_open` `CaseI101:359`; `caseI102_enters_no_ledger` `CaseI102:287`; none fake, i.e. no `:= True`) and 2 parameterised (`ci101Band2Holds` `CaseI101:231`, `ci101Band3Holds` `CaseI101:234`) — and **zero `:= True`**. An eighth grep hit is **not a declaration**: `A308CutFreeLOneMinimalRefutation.lean:10` is a **docstring quotation** of A296's obligation, indented inside the header. This is exactly PITFALL-3 of `[D8]` §5.3 recurring in a new module, on the module that *discharges* the obligation it quotes.

### 0.2 Citation key (every counted cell 实测 this wake unless marked)

| key | module (`scratch-codex/…`) | md5 | lines | bytes | thm | prints | status |
| :--- | :--- | :--- | ---: | ---: | ---: | :-: | :--- |
| `[A308]` | `persist-a-width/A308CutFreeLOneMinimalRefutation` | `33b879a4b94a` | 179 | 8,575 | 5 | 6 | **PASS**, post-microfix |
| `[R146]` | `persist-c/Round146RankUsedPrefixLadder` | `808977a97e3e` | 358 | 15,755 | 13 | 13 | **PASS**, post-microfix |
| `[BP150]` | `persist-bprime/BP150VoltageHalfMassIdentity` | `11002159bd9f` | 390 | 17,526 | 16 | 16 | **PASS**, as delivered |
| `[CI101]` | `persist-d/CaseI101Family19Band23KernelSweep` | `85e7a0fa7c53` | 439 | 23,186 | 68 | 68 | **PASS**, as delivered |
| `[CI102]` | `persist-d/CaseI102Family18Band1Assembly` | `0dd61ce53799` | 313 | 14,939 | 14 | 14 | **PASS**, as delivered |
| `[A309]` | `persist-a-width/A309CutFreeEightObstruction` | `3552b74caee5` | 476 | 24,929 | 50 | 50 | **REJECTED `[R]`** |
| `[R147]` | `persist-c/Round147UnicyclicRankOneWindow` | — | — | — | — | — | **MISSING `[M]`** |
| **Σ(5 accepted)** | — | — | **1,679** | **79,981** | **116** | **117** | §5 refuses the axiom Σ |

**`[A308]` prints 6 rows but declares 5 theorems**, and the difference is not a defect: the sixth `#print axioms` (`:155`) names `a308_honesty_boundary`, a **`def : Prop`**, not a theorem. `thm = prints` is a *heuristic* for a well-formed audit block, not an invariant — a module that prints its honesty boundary honestly will violate it. §5 returns to this, because the round-36 ledger's `Σ 117 theorems` is this number.

### 0.3 The two tools and the census

| key | path | md5 | lines | bytes | tier |
| :--- | :--- | :--- | ---: | ---: | :--- |
| `[GATE36]` | `scripts/gate_round36.py` | `75ab4f9ceb37` | 4,197 | 194,408 | tool |
| `[GATE36DOC]` | `research/GATE_TOOL_ROUND36.md` | `b9d93ca39910` | 445 | 23,202 | tool report |
| `[F9C36]` | `scripts/fam_census_round36.py` | `429c89b45b48` | 1,958 | 85,493 | `[E]` |
| `[F9-36]` | `research/F9_ROUND36.md` | `4f2c194793a3` | 534 | 29,079 | `[E]` |

`[GATE36]` is `PASS_PARTIAL` and its *requested* capability works (§2 L6); `[F9C36]` is `PASS` on two byte-identical runs (`cmp` clean, md5 `80223cc3eaea0e5191a0d00cd2a82a5a` for `fam_census_round36.all.log` and `all2.log` — re-digested this wake). Neither is a proof and neither enters §6.

---

## 1. What round 36 is

### 1.1 The shape, in one paragraph

Round 36 was dispatched to make the campaign's **strongest published claim rest on its smallest kernel fact** (`research/CAMPAIGN_STATE.md:7158`). It succeeded at that and at three other things: the `L = 1` refutation of `a296_cutFreeCountingObligation` became **kernel** (`[A308]`), Front C's self-imposed `k ≤ 8` ceiling became a proved **`k ≤ 24` at `N ≤ 120`** ladder (`[R146]`), Front B′'s retired object acquired its **half-mass identity** (`[BP150]`), and family 19's `min_t = 5` was **localised to two named clauses in bands 2 and 3** (`[CI101]`, kernel) while family 19's band-1 **recurrence** was assembled from twelve class lemmas for the first time (`[CI102]`). It also produced the campaign's **first `REJECTED`** module since the gate convention was adopted (`[A309]`) and its second `MISSING` lane in three rounds (`[R147]`).

### 1.2 The tally, and an arithmetic defect in the record

`research/CAMPAIGN_STATE.md:7424` says "10 lanes dispatched, **9 gated = 8 `PASS` + 1 `PASS_PARTIAL`**, 1 `REJECTED` (`A309`), 1 `MISSING` (`Round147`)". That sums to **11**, not 10, and the `PASS` count is one too high: `PASS_PARTIAL` is one of the eight, not an addition to them. The lane-by-lane outcome, which is what the ten rows of §2 support, is:

| outcome | lanes | count |
| :--- | :--- | -: |
| `PASS` | F10, P7, P5, F9, P4, P1, P2 | **7** |
| `PASS_PARTIAL` | F8 | **1** |
| `REJECTED` | P3 (`A309`) | **1** |
| `MISSING` | P6 (`Round147`) | **1** |
| **total** | — | **10** |

**7 + 1 + 1 + 1 = 10.** The record's `8 PASS` is the count of *accepted* lanes (7 + the partial); writing it beside `+ 1 PASS_PARTIAL` counts F8 twice. Recorded, not edited (§4.4, D1).

**The `A309` rule, stated once and applied everywhere below:**
> **`A309` is UNVERIFIED / REJECTED.** It is not a theorem source, not an axiom profile, not a line in any Σ, and **no `n = 8, L = 12` number is quotable from this campaign until a repaired module passes the gate** (`A310`, round 37 P1). Its docstrings contain numerals; a docstring is not a proof, and the rows that would have certified them did not elaborate.

---

## 2. The round-36 delta: ten rows, five quartets

### L1 `[A308]` — the minimal refutation, as kernel (179 ls · `33b879a4b94a`)

**PROVED (kernel, after the §3 microfix).** `a308_cutFreeList_five_one` (`:69`): `(a296_cutFreeList 5 1).length = 2`, a single `decide`. `a308_general_L1_refutation` (`:81`): for **any** `f : Nat → Nat` with `f 1 = 2`, and **any** `a b` with `0 < b` and `a < 2b`, the universal bound `¬ (∀ (_n : Nat) (L : Nat), f L * b^L ≤ a^L)` — pure `Nat`, no closed form, no growth rate, no `Real`. `a308_cutFreeCountingObligation_false_minimal` (`:99`): `¬ a296_cutFreeCountingObligation`, by unpacking the obligation's own `∃ a b` and applying `:81` at `f := fun L => (a296_cutFreeList 5 L).length`. `a308_minimal_refutation_inhabited` (`:117`): the explicit `(a, b) = (1, 1)`, whose bound fails at `(n, L) = (5, 1)` because `2 · 1 = 2 > 1 = 1^1`. And `a308_honesty_boundary` (`:144`) is a **real conjunction** — the parametric `L = 1` lemma **∧** A304's `43·2^(L−6)` tail — **proved** by `a308_honesty_boundary_holds` (`:150`), so the file itself states that the two refutations are two theorems.

**LICENSES** — the published phrase "refuted twice" is now **twice-proved**: the obligation is false at the single point `(n, L) = (5, 1)` by instantiation alone (`:99`), and false asymptotically for every `C = a/b < 2` over `L ≥ 8` by `[A306]`. The minimal half carries **no** `L ≥ 8`, **no** `43/64`, **no** `A306`: it uses one census and one `Nat` inequality, and it is inhabited at `(1,1)` (`:117`). Consequence a reader may rely on: `a296_cutFreeCountingObligation` has a **single-point refutation** that a reader can check without any of the campaign's closed-form machinery.

**DOES NOT LICENSE** — **nothing asymptotic**: the `L = 1` half is independent of every `f L` with `L ≥ 2` by construction, so it says nothing about growth, density, or the `43/64` plateau; the plateau is the **second conjunct** of `:144`, inherited from A304, not a new theorem. **Nothing at `n ≠ 5`** (`:170`–`:172`), **nothing about a richer word→block map** (`:171`–`:172`), **nothing about trajectories/highways** (`:160`–`:163`). It does not bound the smallest violating `L` for arbitrary `(a, b)` — that is A306's `L = max 8 (2b)`, a different theorem. And the header's sentence "`#print axioms` reports `[]` (no axioms at all) for all four refutation theorems" (`:43`–`:44`) is **not evidence**: the record's gate reports all six rows as `[propext]` (the last also `Quot.sound`; `research/CAMPAIGN_STATE.md:7381`), and the archived log cannot arbitrate (§5.2).

**AXIOM PROFILE** — `—` (§5.2: the only archived log for this module is a pre-fix failed compile; the record [转述] says six rows, all `[propext]`, the last also `Quot.sound`).

### L2 `[R146]` — the ladder to the measured top (358 ls · `808977a97e3e`)

**PROVED (kernel, after the §3 microfix).** The universal step law `r146_step_by_one` (`:97`): every step is `0` or `+1`, for every state. Monotonicity `r146_nondecreasing` (`:111`) and `r146_monotone` (`:118`). Three closed values: `rUsedUpTo blank 0 = 0` (`:137`), `= 24` at `113` (`:142`) and at `120` (`:151`). The telescoping `r146_strict_count_eq_diff` (`:163`): the number of strict steps in `[0,N)` equals `rUsedUpTo s N − rUsedUpTo s 0`, for every state; the closed count `r146_strict_count_le_120` (`:189`): exactly **24** strict indices in `[0,120)`. The discrete intermediate-value `r146_reaches_all` (`:203`): a `0/+1` walk that reaches `K` at `N` hits **every** `k ≤ K` at some `n ≤ N`. The prefix ladder `r146_blank_prefix_ladder` (`:240`): `∀ k ≤ 24, ∃ N ≤ 120, rUsedUpTo blank N = k`. The top plateau `r146_blank_plateau_top` (`:256`), witness `N = 113`; the inhabited rung `r146_ladder_inhabited` (`:275`), witness `(blank, 120)`; and the ten-conjunct `r146_master` (`:308`), which does **not** include the open `Prop`.

**LICENSES** — `[R145]`'s self-imposed `k ≤ 8` ceiling is **gone in the direction that matters**: the ladder is proved to the largest value that is true by closed measurement, **24**, with the horizon `N ≤ 120` named inside every theorem. The ingredient that makes this a theorem rather than a table is `r146_reaches_all` (`:203`) plus the `0/+1` law (`:97`): within a finite horizon, the ladder is now a **consequence** of the closed endpoints and the step law, not a list of 25 separate `decide`s.

**DOES NOT LICENSE** — **no unboundedness**: `r146_blank_unbounded_open` (`:293`) is a real bare `Prop`, never asserted and never refuted, and the file's own docstring explains why a finite ladder cannot prove it. **No `∀ k`**, no rate, no rank-divergence claim (the campaign's `Round142`/`Round143` carry that, not this file). **No other state**: the symbolic laws are `∀ s`, but every numeral — `24`, `113`, `120`, the strict set — is about `blank` only. **No trajectory/highway statement.** And the record's parenthetical "(`rUsedUpTo blank 113 = 23`, `… 120 = 24`)" (`research/CAMPAIGN_STATE.md:7412`) is **wrong about 113**: the theorem at `:142` states `= 24`, and the file's own measured table (`:44`) puts `firstHit[24] = 113`. The value is `24` at both endpoints; the plateau `113..120` is what `:256` proves. This is a record typo, not a module defect (§4.4, D3).

**AXIOM PROFILE** — `—` (§5.2: the archived log is **0 bytes**; the record [转述] says 13/13 printed, `[propext, Quot.sound]` × 9 and 4 axiom-free, 0 `choice`).

### L3 `[BP150]` — the half-mass identity (390 ls · `11002159bd9f`)

**PROVED (kernel).** The no-division half-mass pair, stated over `bp150_halfSum` (`:172`) and `bp148_binomial`, with `bp149_binRow_eq_pow` as the row sum: `bp150_half_mass_even` (`:281`), `2·Σ_{p≤m} C(2m,p) = 2^(2m) + C(2m,m)`; `bp150_half_mass_odd` (`:307`), `Σ_{p≤m} C(2m+1,p) = 2^(2m)`. The splitting lemmas that make them one-line consequences rather than inductions: `bp150_even_binrow_split` (`:240`), `bp150_odd_binrow_split` (`:258`), resting on the reflection pair `bp150_even_upper_eq_lower` (`:195`) / `bp150_odd_upper_eq_lower` (`:217`) and the Pascal symmetry `bp150_binomial_sym` (`:133`). The `fiberCount` translations `bp150_voltage_nonneg_half_even` (`:325`) / `_odd` (`:336`), and two closed-numeral witnesses at **0 axioms**: `bp150_witness_even_4` (`:347`, `1+4+6 = 11` and `2·11 = 2^4 + 6`) and `bp150_witness_odd_3` (`:354`).

**LICENSES** — the retired port quantity's **sign balance** is now exact at every finite `N`: the `Q ≥ 0` fiber mass is `2^(N−1)` for odd `N` and satisfies `2·Σ = 2^N + C(N, N/2)` for even `N`. In `fiberCount` language (`:325`, `:336`), not probability language. Second: the identities are **division-free**, which is the only form in which they are `Nat`-clean — the header's `m = 0` analysis (`:12`–`:17`) is why.

**DOES NOT LICENSE** — **Front B′ is not revived** (`:42`–`:46`): every statement is finite-`N` exact counting of `Q = N − 2p`, the already-retired linear re-encoding. **No `o(N)`, no sublinear, no midpoint-word, no highway, no asymptotics** — the header says explicitly that the negative is prose because Lean cannot state the absence of an asymptotic claim (`:50`–`:52`). And the theorem named `bp150_front_bprime_still_retired` (`:364`) proves **only the conjunction of the two identities**; its name asserts a retirement its statement does not contain. Identifier overstates statement — the same class as `[CI100]`'s `caseI100_clause_count` (`[D8]` §2 L7), and it must not be quoted as "retirement is proved".

**AXIOM PROFILE** — `[]` **2** (`:347`, `:354`) · `[propext]` **1** (`:86`) · `[propext, Quot.sound]` **13** · `choice` **0** · `sorryAx` **0**. 实测 from `research/gate-logs-2026-12-10-round36/BP150VoltageHalfMassIdentity.lean.log` (16 rows, `2 + 14`).

### L4 `[CI101]` — bands 2/3 swept, `min_t = 5` localised (439 ls · `85e7a0fa7c53`)

**PROVED (kernel).** 24 band-2 clauses (`E` 10, `N` 10, `W` 1, `S` 3) + 4 band-3 (`E` `Am2`/`B`, `N` `A`/`B`) = **28**, and the count is **measured from the lists**, not written down: `ci101_band23_clause_count` (`:191`) is `(band2Clauses 0 0).length + (band3Clauses 0 0).length`, and `… _eq : … = 28` (`:193`) is a `decide`. All 28 are inhabited at `t = 5` with closed numerals (e.g. `⟨99, …⟩` at `:194` ff.). At `t = 4` **exactly two** are empty, and they are named: `ci101_W_b2_empty_at_4` (`:313`) and `ci101_N_b3_B_empty_at_4` (`:323`), both by `omega` over `Int` (whence `[propext, Quot.sound]`, and **0** `choice`). The four-way conjunction `ci101_min_t_five_bands_all` (`:345`) bundles the two emptinesses with `ci101Band2Holds 5` and `ci101Band3Holds 5`.

**LICENSES** — *inside the candidate table*, `min_t = 5` is **localised**: the need for `t = 5` is carried by exactly `W_b2` (band 2) and `N_b3_B` (band 3), the other 26 band-2/3 clauses are non-empty already at `t = 4`, and all 28 are non-empty at `t = 5`. That agrees with `[CI99]`'s bulk `ci99_all_hold_5` and, for the first time, **per clause**. It also licenses the counting style: 28 is a measurement of two list lengths, the exact form round 35 asked for after `ci99_t4_empty_count := 2`.

**DOES NOT LICENSE** — **family 19 is not proved** (`族 19 未证明`; `:47`); **the 88-clause table is not complete** — the file says COUNTING, NOT COMPLETENESS (`:47`) and its table is a mechanical extrapolation, not BFS-cross-checked; **`cap101` is not a theorem**; **band 0 is not per-clause** here (its 20 clauses are covered only by `[CI99]`'s bulk theorem — which is why §4 E1's mislabelling was invisible for a round); and `def caseI101_table_extrapolation_open` (`:359`) is a genuine conjunction that is then **proved** as `caseI101_table_extrapolation_open_true` (`:364`) — the suffix `_open` is a misnomer for a proved fact, recorded in round 36 and still unfixed.

**AXIOM PROFILE** — `[]` **60** · `[propext]` **2** (`band2_hold_5`, `band3_hold_5`) · `[propext, Quot.sound]` **6** · `choice` **0** · `sorryAx` **0**. 实测 (68 rows, `60 + 8`).

### L5 `[CI102]` — the first real assembly (313 ls · `0dd61ce53799`)

**PROVED (kernel).** `caseI102_class_lemmas_suffice` (`:128`): under the band-1 prefix predicate `pred96`, the potential advances by the **unit** vector — `phi96 t (succPQ (a96 t) (b96 t) (L,d) c).1 = addPoint (phi96 t L) (u34 (turn c d))` — obtained by a real `rcases` chain over the four headings and three run classes, each branch dispatched to the matching `case96_<D>_b1_r<j>`. `caseI102_band1_drift_exact` (`:208`) states the same as a `subPoint` difference. `caseI102_drift_level_neutral` (`:222`): `lvl (a96 t) (b96 t) (b96 t, −(a96 t)) = 0`. And the non-vacuity row `caseI102_band1_inhabited` (`:267`): `(t, L, d) = (4, 47, east)` with `pred96 4 47 east`, at **0 axioms**, plus five 0-axiom closed-numeral witnesses including `a96 4 = 43` and `b96 4 = 39` (`:233`, `:236`).

**LICENSES** — the **band-1 recurrence** half of `caseI96_step_open` is discharged, composed from twelve *existing* lemmas rather than re-stated as a thirteenth bare obligation; the family-19 parameter block read from source is `a96 = 11t − 1`, `b96 = 10t − 1` (`:107`, `:111`); and the file's own bridge shows precisely how a per-step unit vector becomes the period drift: **by summing**, over a `ConsistentWord`, not by equality at one step.

**DOES NOT LICENSE** — **the closure conjunct is not proved** (`:74`–`:78`): a band-1 successor lands in band 0 or 2, `pred96` is band-1-only, so closure needs the full multi-band `q = 9` table that `CaseI96` marks TODO. `no_drift` and the sharp excess bound are downstream of that and remain OPEN. **Family 19 and family 18 are both NOT proved**, and `caseI102_enters_no_ledger` (`:287`) is the bare `Prop` that says so — it is **not** a theorem and `:287` must never be counted as one. **The twelve class lemmas are `CaseI96`'s**, not this file's: `[CI102]` proves the **composition**, and its own theorems are three, not fifteen.

**AXIOM PROFILE** — `[]` **11** · `[propext, Quot.sound]` **1** (`:222`) · `[propext, Classical.choice, Quot.sound]` **2** (`:128`, `:208`, both `omega`-over-`Int` and declared) · `choice` **2** · `sorryAx` **0**. 实测 (14 rows, `11 + 3`).

### L6 `[GATE36]` — `PASS_PARTIAL`, and the partial is a policy change

**PROVED (tool, by execution — 转述, not re-run by this lane).** `--selftest` → `SELFTEST_PASS=130/130` (POS 72 / NEG 58), `SELFTEST_RECORDS_PER_CASE=1`, `SELFTEST_ENCODES_ARTIFACT=0`, `ARTIFACT_FLIP_CONTROLS=4/4`, and — the guarantee that matters — `SUBPROCESS_IMPORTED=False`, `NETWORK_IMPORTS=none`: the tool **cannot** start a compiler even by accident. It fixes both round-35 defects on real bytes: `gate_round35.py --module S113` → `WITNESS_ABSENT … PASS_PARTIAL`, `gate_round36.py --module S113` → `WITNESS_STRUCT_ONLY_RECLASSIFIED n=3 … PASS`; and `gate_round35.py --module BP149` → `SORRYAX_IN_LOG=1 … FAIL` (the lane's own `  sorryAx: 0` echo) while `gate_round36.py --all --round 35` → BP149 `PASS`. `--ledger-remeasure --round 35` → `SIGMA_PRINTED=237`, `SIGMA_ZERO_AXIOM=140`, `SIGMA_LINES=3850`, `SIGMA_REFUSED=0`.

**LICENSES** — the structural witness detector exists and fires in both directions (`WITNESS_NAME_ONLY_RECLASSIFIED n=2`, `WITNESS_STRUCT_ONLY_RECLASSIFIED n=28`), the `sorryAx`-echo false positive is fixed at the tool rather than in a note, the round-35 Σ now has an executable third path, and `--archive-check` treats a missing `.summary` as informational and only a missing **log** as fatal.

**DOES NOT LICENSE** — **any mathematical claim**, and **its own round-34 verdict**: `--all --round 34` under `[GATE36]` returns **5 `PASS` + 2 `PASS_PARTIAL`** where round 34 was accepted **7/7**, demoting `A304`/`A305` with `WITNESS_ABSENT` although both have explicit `∃` inhabitants (`A304…lean:389`, `:398`, `:412`). The new conjunct requires the witness to be **axiom-free**, which the non-vacuity rule never asked for. That is a **policy change smuggled into a defect fix**, and no ledger entry may be rewritten by it. Round 37 F8's brief splits the axis accordingly.

### L7 `[F9C36]` — `PASS`, and four numbers that are `[E]`

**PROVED (external computation — 转述; no census script executed by this lane).** Two byte-identical runs, RC 0. `CLAUSES_PARSED=88  BAND1=40  NONBAND1=48  BAND23=28  BAND0=20` (`fam_census_round36.all.log:252`) — the machine form of the forward rule §4 E1 adopts. `FAM19_MIN_T_GEOM=4` against `FAM19_MIN_T_BAND23 = FAM19_MIN_T_FULL = 5` (`:250`): a pure geometry engine, with **no clause evaluation**, puts the minimum at `4`, so the `5` is produced entirely by band 2's `o ≤ m − 1` endpoint. `EMPTY_AT_T4=2 (N_b3_B, W_b2)`, `EMPTY_AT_T5=0`. And its own `n = 8` column, which is **`[E]` and nothing else**.

**LICENSES** — `min_t = 5` is reproduced by a second, clause-independent path, and the `band23` partition is now asserted as five numbers rather than one subtraction. **This is the round's sharpest negative**: the whole weight of `min_t = 5` sits on **one extrapolated endpoint inside a band nobody BFS-cross-checked**, which names one line to attack instead of a table of 88.

**DOES NOT LICENSE** — theorem status for anything; the `n = 8` column (`TIER: EVIDENCE`, `F9_ROUND36.md:3`) is **not** a substitute for the rejected kernel module, and after §1.2 it is not quotable either; nothing above `t = 200`, `L = 20`, `n ∉ {5,8}`, band ∉ {0,1,2,3} (`F9_ROUND36.md:241`, `:413`).

### L8 `[D8]` — the predecessor (391 ls · `a9a55db0dead`)

**PROVED (paper, self-consistency only).** Round 35's ten rows with pairs, its Σ (`3,850 / 237 / 140 / 22 / 6 def:Prop`), its four measurement pitfalls, and its §7 IN-FLIGHT table.

**LICENSES** — round-35 facts only; its Σ reproduces the round-35 closeout cell-for-cell, which this lane re-checked in round 36 and the Lead re-checked again.

**DOES NOT LICENSE** — any round-36 fact. Its §7 called `A308` "IN-FLIGHT … not a result"; `A308` is now a gated kernel theorem (§2 L1), and that supersession is not an erratum: §7 named its own scope ("nothing in §7 is a result").

### L9 `[A309]` — **REJECTED** (476 ls · `3552b74caee5`)

**WHAT IT CLAIMS.** A `n = 8` / `n = 10` obstruction to the `2^(L−8)` doubling law, with chunked `decide` censuses, ten `#print axioms` blocks, and a header that asserts `TIER: KERNEL` and "no `sorry`".

**WHAT THE BYTES SAY.** The only archived log is `research/gate-logs-2026-12-10-round36/A309CutFreeEightObstruction.lean.log` (98 lines, mtime `15:19`). Its **first 24 lines are `(kernel) excessive memory consumption detected`** (the record says 23 — §4.4 D4), followed by `No goals to be solved` at source `:332`, `EXIT=1` after 181 s. Of the 50 printed rows, **8 literally name `sorryAx`**; **25** have an axiom set containing `sorryAx` **or naming the theorem itself** (the placeholder shape a failed elaboration leaves); **32** are in the transitive closure of those. **All 50 prints are present** — so a gate that counts printed rows without reading their axiom sets would report `50/50 PASS` on a module whose `L = 12` censuses never elaborated.

**STATUS.** `REJECTED`. It enters no ledger, no artifact, no Σ. **No numeral from it is quotable**, its docstrings included, and per §1.2 no `n = 8, L = 12` number is quotable from this campaign until `A310` passes.

**LICENSES** — nothing. A rejected file licenses no mathematical claim, and its `def … : Prop := False` rows (`:412`, `:415`) are not honesty markers either: they are vacuous placeholders.

**DOES NOT LICENSE** — even the shape of the obstruction. The diagnosis that the chunk must be ≤ 64 words is the **Lead's inference from the memory failures**, not a theorem in the file (`research/CAMPAIGN_STATE.md:7420`).

### L10 `[R147]` — **MISSING**

`find . -name 'Round147*'` returns nothing; there is no source, no log, no summary. This is a `MISSING` lane, **not** evidence that `Round139`'s corridor is hard, and it is re-dispatched as round 37 P2 (`research/CAMPAIGN_STATE.md:7439`). The forward rule stands: **a missing file is `MISSING`; a memory-cap failure is `REJECTED`; neither is evidence about the target.**

### 2.1 The ten pairs, in one table

| lane | LICENSES (cite) | DOES NOT LICENSE (cite) |
| :--- | :--- | :--- |
| `[A308]` | `¬ obligation` at `(5,1)` (`:99`); parametric over any `f 1 = 2` (`:81`); inhabited `(1,1)` (`:117`) | tail / growth / `43/64` (`:160`, `:144` second conjunct); `n ≠ 5` (`:170`); richer map (`:171`) |
| `[R146]` | `0/+1` law (`:97`); IVT (`:203`); ladder `∀k ≤ 24`, `N ≤ 120` (`:240`); 24 strict indices (`:189`) | unboundedness (`:293`); `∀ k`; any rate; states ≠ `blank`; `113 = 23` (it is `24`) |
| `[BP150]` | `2·Σ = 2^N + C(N,N/2)` (`:281`); odd `Σ = 2^(N−1)` (`:307`); witnesses at 0 ax (`:347`, `:354`) | B′ revival (`:42`); `o(N)` / sublinear / highway (`:50`); "retired is proved" (`:364` is a conjunction) |
| `[CI101]` | 28 measured from lists (`:191`, `:193`); forcing pair `W_b2`/`N_b3_B` (`:313`, `:323`); all 28 at `t=5` | family 19; completeness (`:47`); `cap101`; band 0 per clause; `_open` naming (`:364`) |
| `[CI102]` | band-1 recurrence (`:128`); unit displacement (`:208`); drift level-neutral (`:222`); inhabitant `(4,47)` (`:267`) | closure (`:74`); `no_drift`; excess; families 18/19; any ledger entry (`:287`) |
| `[GATE36]` | structural witness axis, both directions; `sorryAx`-echo fixed; Σ third path | any math; its own round-34 demotions (`A304`/`A305` have real witnesses) |
| `[F9C36]` | `BAND0=20 / BAND23=28` measured (`log:252`); `MIN_T_GEOM=4` (`:250`) | theorem status; the `n = 8` column after §1.2; `t > 200`, `L > 20` |
| `[D8]` | round-35 facts and Σ only | any round-36 fact; its §7 status for `A308` |
| `[A309]` | **nothing** | everything, including its own `TIER: KERNEL` header and all docstring numerals |
| `[R147]` | **nothing** (no file) | any inference from absence |

### 2.2 Verbatim signatures

```
[A308]  a308_cutFreeList_five_one : (a296_cutFreeList 5 1).length = 2                    -- :69
        a308_general_L1_refutation (f : Nat → Nat) (a b : Nat)
          (hf : f 1 = 2) (hb : 0 < b) (hab : a < 2*b) :
          ¬ (∀ (_n : Nat) (L : Nat), f L * b^L ≤ a^L)                                    -- :81
        a308_cutFreeCountingObligation_false_minimal : ¬ a296_cutFreeCountingObligation   -- :99
        a308_minimal_refutation_inhabited :
          ∃ a b, 0 < b ∧ a < 2*b ∧ ¬ (∀ n L, (a296_cutFreeList n L).length * b^L ≤ a^L)   -- :117
        def a308_honesty_boundary : Prop := (parametric L=1) ∧ (∀ L ≥ 8, |cutFree 5 L| = 43·2^(L−6))
                                                                                          -- :144 (BARE, TRUE)
[R146]  r146_step_by_one (s) (N) : rUsedUpTo s (N+1) = rUsedUpTo s N ∨ … = rUsedUpTo s N + 1
                                                                                          -- :97
        r146_reaches_all (s) : ∀ N K, rUsedUpTo s N = K → ∀ k ≤ K, ∃ n ≤ N, rUsedUpTo s n = k
                                                                                          -- :203
        r146_blank_prefix_ladder (k) (hk : k ≤ r146_K) : ∃ N, N ≤ r146_Nmax ∧ rUsedUpTo blank N = k
                                                                                          -- :240
        r146_blank_value_at_113 : rUsedUpTo blank 113 = 24                                -- :142
        def r146_blank_unbounded_open : Prop := ∀ k, ∃ N, k ≤ rUsedUpTo blank N           -- :293 (BARE)
[BP150] bp150_half_mass_even (m) : 2 * bp150_halfSum (2*m) m = 2^(2*m) + bp148_binomial (2*m) m
                                                                                          -- :281
        bp150_half_mass_odd (m) : bp150_halfSum (2*m+1) m = 2^(2*m)                        -- :307
        bp150_witness_even_4 : Σ = 11 ∧ 2^(4−1) + C(4,2)/2 = 11 ∧ 2·Σ = 2^4 + 6           -- :347, 0 ax
[CI101] ci101_band23_clause_count : Nat := (band2Clauses 0 0).length + (band3Clauses 0 0).length
                                                                                          -- :191
        ci101_band23_clause_count_eq : ci101_band23_clause_count = 28                     -- :193
        ci101_W_b2_empty_at_4    : ¬ (∃ L : Int, clauseW_b2 4 L = true)                   -- :313
        ci101_N_b3_B_empty_at_4  : ¬ (∃ L : Int, clauseN_b3_B 4 L = true)                 -- :323
[CI102] caseI102_class_lemmas_suffice {t L} {d} {c} (ht : 4 ≤ t) (hp : pred96 t L d) :
          phi96 t (succPQ (a96 t) (b96 t) (L,d) c).1 = addPoint (phi96 t L) (u34 (turn c d))
                                                                                          -- :128
        caseI102_drift_level_neutral (t) : lvl (a96 t) (b96 t) (b96 t, -(a96 t)) = 0      -- :222
        caseI102_band1_inhabited : ∃ t L d, t = 4 ∧ L = 47 ∧ 4 ≤ t ∧ band1 t L ∧ pred96 t L d
                                                                                          -- :267, 0 ax
```

---

## 3. The two LEAD_MICROFIXes

Both repaired **Lean defects**, neither touched a statement, and both are recorded as deviations from the campaign's "md5 stable before == after" rule: the md5 *below* is the accepted file's, stable under the Lead's own compile; the md5 *above* is the lane's delivered bytes and **cannot be re-derived from disk** (the pre-fix bytes are gone). So the pairs are 转述 from the record, and the post-fix digests are 实测.

### 3.1 `[A308]` — three binder annotations

**As delivered:** `error(lean.inferBinderTypeFailed): Failed to infer type of binder 'n'` at three sites, which poisoned three rows into `sorryAx`. **Cause:** the statement `¬ (∀ n L, f L * b^L ≤ a^L)` never uses `n` in its body, so Lean cannot infer its type from the proof and cannot default it at the telescope. **Edit, exactly three sites:**

| line | before | after |
| ---: | :--- | :--- |
| 83 | `¬ (∀ n L, f L * b^L ≤ a^L)` | `¬ (∀ (_n : Nat) (L : Nat), f L * b^L ≤ a^L)` |
| 104 | `have hfuniv : ∀ n L, …` | `have hfuniv : ∀ (_n : Nat) (L : Nat), …` |
| 146 | same as 83, inside `def a308_honesty_boundary` | same as 83 |

`619ca462f5995e6074926f65e423c8ce` → **`33b879a4b94a064f3d2531f9f35396c8`** (post-fix digest 实测 this wake). **No statement, no proof term, no numeral changed**: the three `_n` binders are dead by construction, and the parametric lemma is still applied at `(0, 1)` in `:104`–`:107`. All three sites are visible in the accepted bytes at `:83`, `:104`, `:146`.

### 3.2 `[R146]` — one stray tactic

**As delivered:** `EXIT=1`, exactly one error, `Round146RankUsedPrefixLadder.lean:193:2: error: No goals to be solved`. The proof was

```
rw [r146_strict_count_eq_diff blank 120]
rw [r146_blank_value_at_120, r146_blank_value_at_0]
omega          -- line 193
```

and the two rewrites already close the goal, so `omega` faced no goals. **Edit: delete line 193 and nothing else.**

`fcb54d03fb607ff4b058f0fa6083640c` → **`808977a97e3e5f14ab78d5c91db092f4`**. The statement of `r146_strict_count_le_120` (`:189`), its two rewrites (`:191`, `:192`) and its numeral `24` are unchanged in the accepted bytes; the file is warning-clean under `-DwarningAsError=true`, which the two rewrites had to be for the edit to be one line.

### 3.3 Why the archive cannot corroborate either fix

- `research/gate-logs-2026-12-10-round36/A308CutFreeLOneMinimalRefutation.lean.log` is **555 B / 11 lines / mtime 15:00** and contains **one error**: `unknown module prefix 'A229WidthParityMaster'` — a compile of a *pre-import-fix* file. The accepted source is mtime **17:53**. The archive therefore holds **no compile of the accepted bytes**.
- `research/gate-logs-2026-12-10-round36/Round146RankUsedPrefixLadder.lean.log` is **0 B / mtime 15:09**. There is **no** log at all.

Consequence: both modules are **`PASS` on the Lead's gate** (`research/CAMPAIGN_STATE.md:7375`–`:7381`, which states `EXIT=0`, 0 errors, 0 warnings, 0 memory-cap hits, md5 stable across the Lead's compile) and **unmeasurable by this lane**. §5 refuses the Σ rather than printing the record's numbers as if I had measured them.

---

## 4. ERRATA — the three Lead errors round 36 confirmed

All three are **Lead** errors, caught by a lane or by the census; none entered a proof, none is in a `.lean` file, and **none of the three changes a number in §2**. The third paragraph of each is the part worth reading, because each was caught by a *different* mechanism and the mechanisms are the rules.

### E1 — the complement written down without looking inside it

**What I said.** My brief to P5 and F9 described `[CI99]`'s table as "88 clauses, band 1 = 40, **band 2/3 = 48**" (`research/CAMPAIGN_STATE.md:7313`).

**What is true.** The partition of the 88 is **20 / 40 / 24 / 4** — band 0 = 20 (`W_b0` 10 + `S_b0` 10), band 1 = 40 (`E` 9 + `N` 11 + `W` 10 + `S` 10), band 2 = 24 (`E` 10 + `N` 10 + `W` 1 + `S` 3), band 3 = 4 (`E` 2 + `N` 2) — so **band 2/3 = 28**, and my `48` was `20 + 28`, i.e. **band 0 plus bands 2/3**, mislabelled. The `48` was a subtraction (`88 − 40`) whose complement I never enumerated.

**How it was caught.** Twice, independently, in the same hour. P5 counted the two band lists and proved `ci101_band23_clause_count = 28` from their **lengths** (`[CI101]`:191, `:193`); F9's parser asserted all five numbers at once (`fam_census_round36.all.log:252`: `CLAUSES_PARSED=88  BAND1=40  NONBAND1=48  BAND23=28  BAND0=20`). Two disjoint code paths, same answer, and the tool now prints the complement's **internal** split so it cannot again be labelled by subtraction.

**Forward rule (adopted, `research/CAMPAIGN_STATE.md:7451`).** *A complement is a set that must be enumerated.* `band23 = 88 − 40 − 20 = 28`, never `88 − 40 = 48`.

### E2 — the family identified by a file name

**What I said.** My brief to P7 named "family 18 (`c = 10`, `(10t−1, 9t−1)`, `q = 8`) **in `CaseI96Family18Assembly.lean`**" (`research/CAMPAIGN_STATE.md:7297`).

**What is true.** `scratch-codex/persist-d/CaseI96Family18Assembly.lean:97`–`:98` defines `a96 = 11*t − 1`, `b96 = 10*t − 1`, so `c = a − b = 11`, i.e. **`n = 19`** by `FamilyLadderRegistry.lean:68` (`famLadder n a b := ∃ t ≥ 4, a = ((n:Int)−8)t − 1 ∧ b = ((n:Int)−9)t − 1`, hence `c = n − 8`). Family **18** is `CaseI95EighteenthFamilyPrefix.lean:61`–`:62`, `a95 = 10t − 1`, `b95 = 9t − 1`, `c = 10`. So I paired **correct family-18 parameters** with the **wrong file**, and the file's own name is the trap: `CaseI96Family18Assembly` **is family 19's assembly file**.

**How it was caught.** P7 read the imported source and the registry **instead of the brief**, refused the identification in its header (`[CI102]`:14–`22`), and proved the band-1 assembly with the family-19 block the twelve `case96_*` lemmas actually have. The Lead confirmed it from `famLadder`, not from the name. This is the **fourth** round in a row in which a brief of mine carried a family-parameter error (round 35 shipped family 19's block as family 20's).

**Forward rule (adopted, `research/CAMPAIGN_STATE.md:7450`).** *A family's identity is `(a, b)` read from source and matched against `FamilyLadderRegistry` — never a file name, never a Lead's sentence.* The misnomer is recorded, not fixed: `CaseI96` is an accepted module and renaming it would break every import.

### E3 — "the one-step displacement is a component of `(b, −a)`"

**What I said.** That the potential's exact one-step difference is "a component of `(b, −a)`" (`research/CAMPAIGN_STATE.md:7303`).

**What is true.** The one-step displacement is the **unit vector** `u34 (turn c d)`, components `0/±1` (`[CI102]`:128–`133`, `:208`–`:214`). The drift `(b, −a) = (10t−1, −(11t−1))` is the **period sum** of `u34` over a `ConsistentWord` — a different object at a different scale. The file says it in terms: "a one-step equality to a genuine component of `(b,−a)` would be FALSE for every `t ≥ 4`" (`[CI102]`:70–`72`), and it records the bridge as a **separate** theorem, `caseI102_drift_level_neutral : lvl (a96 t) (b96 t) (b96 t, −(a96 t)) = 0` (`:222`), rather than as an instance of the drift lemma.

**How it was caught.** P7 tried to state the brief's sentence, found it unprovable as written, proved the unit form, and wrote the refutation into the module header (`:58`–`:72`) — then the Lead read it. **A statement that is false as written is worse than one that is merely unproved.**

**Forward rule.** *Do not name a sum as a component.* When a per-step object and a per-period object are related by a telescope, the brief must name the telescope, not the endpoint.

### 4.4 Record defects found this lane, **not** counted among the three

These are arithmetic or archival, not mathematical, and none is edited here.

| # | defect | measured | where |
| :-: | :--- | :--- | :--- |
| D1 | round-36 tally sums to **11** ("9 gated = 8 PASS + 1 PASS_PARTIAL, 1 REJECTED, 1 MISSING") | 7 PASS + 1 partial + 1 rejected + 1 missing = **10** | `CAMPAIGN_STATE.md:7424`; §1.2 |
| D2 | "Across the five Lean lanes: **Σ 117 theorems, 6 axiom-free**" | 117 is **printed rows**; theorem declarations are **116** (the 117th print is a `def`, `[A308]`:155). And 6 is the **three new lanes only** (0+4+2); the five-lane zero-axiom total, per the record's own cells, is **77** (0+4+2+60+11) | `CAMPAIGN_STATE.md:7424`; §5.3 |
| D3 | "`rUsedUpTo blank 113 = 23`" | **24** — `[R146]`:142 states `= 24`, and the file's measured table puts `firstHit[24] = 113` (`:44`) | `CAMPAIGN_STATE.md:7416` |
| D4 | A309 "ran the kernel out of memory **23** times … **10** rows poisoned to `sorryAx`" | **24** memory-error lines; **8** rows literally naming `sorryAx`; **25** rows with `sorryAx` or self-reference; **32** in the transitive closure | `CAMPAIGN_STATE.md:7416`, `:7418`; log lines 1–24 |
| D5 | `[A308]`'s archived log is a pre-fix *failed* compile; `[R146]`'s archived log is 0 B | §3.3 | `gate-logs-2026-12-10-round36/` |

D1–D4 are the same genus as round 35's `Σ 2,807+`: **a number written from a subset of the cells it claims to cover.** D5 is a different genus — **an archive that does not contain the artifact it indexes** — and it is the reason §5 refuses.

---

## 5. Σ appendix — **REFUSED**

### 5.1 Method

```
lines   : wc -l <module>                                     # 实测
bytes   : stat -c%s <module>                                 # 实测
md5     : md5sum <module>                                    # 实测
thm     : grep -cE '^(private |protected )?(theorem|lemma) ' <module>
prints  : grep -c '^#print axioms' <module>
def:Prop: grep -cE '^\s*(noncomputable )?def +[A-Za-z0-9_]+.*: *Prop' <module>   # arity-aware
zero-ax : grep -c  'does not depend on any axioms' <log>
dep     : grep -cE 'depends on axioms'             <log>
rows    : grep -cE "^'[^']+' (does not depend on any axioms|depends on axioms:)" <log>
choice  : grep -c  'Classical.choice'              <log>
sorry   : grep -c  'sorryAx'                       <log>
```

The module-side counts are mine; the log-side counts are only as good as the log, and two of the five logs are not compiles of the accepted bytes (§3.3).

### 5.2 Per-module, with `—` where the archive cannot answer

| module | lines | bytes | md5 | thm | prints | `[]` | dep | rows | `choice` | `sorryAx` |
| :--- | -: | -: | :--- | -: | -: | -: | -: | -: | -: | -: |
| `[A308]` | 179 | 8,575 | `33b879a4b94a` | 5 | 6 | **—** | **—** | **—** | **—** | **—** |
| `[R146]` | 358 | 15,755 | `808977a97e3e` | 13 | 13 | **—** | **—** | **—** | **—** | **—** |
| `[BP150]` | 390 | 17,526 | `11002159bd9f` | 16 | 16 | 2 | 14 | 16 | 0 | 0 |
| `[CI101]` | 439 | 23,186 | `85e7a0fa7c53` | 68 | 68 | 60 | 8 | 68 | 0 | 0 |
| `[CI102]` | 313 | 14,939 | `0dd61ce53799` | 14 | 14 | 11 | 3 | 14 | 2 | 0 |
| `[A309]` | 476 | 24,929 | `3552b74caee5` | **not counted** | 50 | **—** | **—** | 50 | **—** | **8 literal / 25 self-ref-or-sorry / 32 closure** |
| **Σ(5 accepted)** | **1,679** | **79,981** | — | **116** | **117** | **REFUSED** | **REFUSED** | **REFUSED** | **REFUSED** | **REFUSED** |

**`UNVERIFIED:`** the axiom profile of `[A308]` and `[R146]` — the only archived log for `[A308]` is a pre-fix failed compile (`unknown module prefix 'A229WidthParityMaster'`, 11 lines) and `[R146]`'s log is **0 bytes**; this lane compiles nothing, so it cannot replace them. The record's numbers (six `[propext]` rows for `[A308]`; `[propext, Quot.sound]` × 9 + 4 axiom-free for `[R146]`) are **转述 at `research/CAMPAIGN_STATE.md:7381`**, not measurements, and are therefore not cells of this table.

### 5.3 Why the Σ is refused, and what may legally be printed instead

**Refused.** A Σ may not be written while any input cell is `—` (round-35 E1's rule, `[D8]` §4). Five cells in row 1 and five in row 2 are `—` for a *stated* reason, so there is no legal `Σ(5 of 5)`.

**Legal, because fully measured** — the metadata Σ over the five accepted modules, all from bytes: **1,679 lines / 79,981 bytes / 116 theorem declarations / 117 printed rows.** Arithmetic: `179+358+390+439+313 = 1,679`; `8,575+15,755+17,526+23,186+14,939 = 79,981`; `5+13+16+68+14 = 116`; `6+13+16+68+14 = 117`.

**Legal, explicitly partial** — `Σ(3 of 5)` over the three modules whose logs are compiles of their accepted bytes: **1,142 lines / 55,651 bytes / 98 theorems / 98 prints / 73 axiom-free / 25 axiom-bearing / 2 `choice` / 0 `sorryAx`**, with `73 + 25 = 98` closing row-wise, and with the domain **three of five** printed beside every cell so that none of them can be quoted as the round.

**The record's own sentence, and why it is not this Σ.** `research/CAMPAIGN_STATE.md:7424` says "**Σ 117 theorems, 6 axiom-free**". Both cells are defensible only as narrower statements than the words around them:

- **117** is printed rows, not theorems. `[A308]`:155 prints `#print axioms … a308_honesty_boundary`, and `a308_honesty_boundary` is a **`def : Prop`** (`:144`). The theorem count is **116**. A reader who greps `#print axioms` gets 117 and concludes "117 theorems"; the file is honest, the summary is not.
- **6** is `0 ([A308]) + 4 ([R146]) + 2 ([BP150])` — the three lanes gated **this wake**. The sentence's subject is "the five Lean lanes accepted", whose zero-axiom total by the same records is **77** (`6 + 60 + 11`). Neither number is wrong in isolation; the label is.

**This is the round-35 `Σ 2,807+` error in a third species**: not a sum over populated cells only, not a complement, but **a total whose label covers more rows than the total does**. Forward rule, adopted here: *a Σ prints its domain in the same cell as its value* — `Σ(3 of 5) = 73` is legal; `Σ = 77` over a five-lane label built from three is not.

### 5.4 `[A309]` in the Σ, and why it is not a row

`[A309]`'s 50 printed rows are **present** and its axiom sets are **poisoned**, which is the exact combination a `prints`-only audit cannot see. It is not a Σ row, its `—` cells are not "unmeasured" (they are *invalid*), and no number from it appears anywhere in this document. Row 6 is included only so that a reader who counts the files finds a verdict rather than an absence.

---

## 6. One licensed sentence

The following is the **only** sentence in this document offered as an externally quotable conclusion from round 36. Everything in §2 is conditional on its stated hypotheses and on the reader accepting the kernel; nothing in §3, §4, §5 or §7 is included, and **no numeral of `[A309]` appears in it**.

> In round 36 the campaign's minimal refutation of the uniform-transport counting obligation became a kernel theorem with an inhabited witness: `(a296_cutFreeList 5 1).length = 2` (`A308:69`), and for every `f : Nat → Nat` with `f 1 = 2` and every `a b` with `0 < b` and `a < 2b` the universal bound `∀ n L, f L · b^L ≤ a^L` is false (`A308:81`), so `¬ a296_cutFreeCountingObligation` is proved at the single point `(n, L) = (5, 1)` without A306's `43/64` closed form (`A308:99`), with the explicit inhabitant `(a, b) = (1, 1)` (`A308:117`).

**Trust note, stated because the sentence must be quotable without it.** This sentence rests on the Lead's gate of the bytes `33b879a4b94a064f3d2531f9f35396c8` (`PASS`, `[propext]` per the record), **not** on an archived log: the round-36 archive holds no compile of the accepted `A308` (§3.3, §5.2). A reader who requires an archived log must treat the sentence as **`PASS (record)` pending re-gate**, and that is the only qualification it needs.

**What the sentence does not say, explicitly.** It does **not** say the refutation is asymptotic — `A308` carries no growth information and the `43/64` plateau is a *separate* theorem (`A308:144`, second conjunct). It does **not** say `A306` is minimal (it is not; `A308` is). It does **not** say anything about `n ≠ 5`, a richer word→block map, a trajectory, a highway, or a density of states. It does **not** say any family of Case I is proved, and it does **not** say the `L = 1` argument bounds the smallest violating `L` for arbitrary `(a, b)`. It is a statement about one `decide` and one `Nat` inequality, and nothing else.

---

## 7. UNVERIFIED — what round 36 did **not** settle

- **`A309` and the `n = 8` obstruction.** `REJECTED` (§2 L9). No numeral from it is quotable, and **no `n = 8, L = 12` number is quotable from this campaign until a repaired module passes the gate** (`A310`, round 37 P1). The census agrees with the module's docstrings; **corroboration of an unproved claim is not a substitute for the kernel** (`research/CAMPAIGN_STATE.md:7454`).
- **The axiom profiles of `[A308]` and `[R146]`** (§5.2) — `UNVERIFIED:` no valid archived log; not recompiled by this lane.
- **Families 16, 17, 18, 19, 20 are all unproved.** `[CI101]` is a kernel fact about **a candidate table's band-2/3 slice**; `[CI102]` closes the band-1 **recurrence** and nothing downstream of closure. `min_t = 5` is not geometry-forced (`F9_ROUND36.md:250`, `MIN_T_GEOM=4`), and the whole of it sits on one extrapolated band-2 endpoint.
- **`r146_blank_unbounded_open`** (`[R146]`:293) is bare. The ladder is `k ≤ 24`, `N ≤ 120`; `∀ k` is untouched by round 36.
- **`Round147` / `Round139`'s corridor** — `MISSING`, no file, no evidence either way.
- **`[GATE36]`'s round-34 demotions** — the tool is not accepted for that purpose; round 34 stays **7/7** and the `A304`/`A305` witnesses are real.
- **The two counting labels** `ci99_t4_empty_count := 2`, `ci99_empty_clauses = count − t45` and `caseI100_clause_count ≡ pred100_clause_count` remain as round 35 left them; round 36 added a fourth of the class, `bp150_front_bprime_still_retired` (§2 L3), and a fifth naming one, `caseI101_table_extrapolation_open_true` (§2 L4).
- **Daytona**: thirteenth consecutive zero-new-data round (`research/CAMPAIGN_STATE.md:7430`); not cited as a result anywhere above.

---

## 8. Publication status

**Nothing was published this round.** No GitHub Release, no Zenodo record, no tag; `v0.3.1` is **deferred by one wake** (`research/CAMPAIGN_STATE.md:7428`). **Concept DOI `10.5281/zenodo.24973140`** and **version DOI `10.5281/zenodo.25035696`** are **unchanged** and remain the current pointers.

The reason for the deferral is stated in the record and it is the right one: the three kernel items named as the `v0.3.1` gate — `[A308]`, `[R146]`, `[BP150]` — **all pass**, but Front A's `n = 8` story is currently a **`REJECTED`** module, and the release note that would ship today would have to say "obstruction open for `n = 8`" with only an `[E]` census behind the obstruction's shape. The sequence is `A310` → gate → `v0.3.1` + deposit in one wake (`:7430`).

Consequently: **this delta is not a publication artifact and must not be cited as one.** It is the round-36 settlement record, and its §5 is a refusal.

---

<!-- self-measure. A file cannot contain its own digest, so `wc -l` and `wc -c` cover this WHOLE file, the md5
     covers it MINUS these three comment lines (`head -n -3`), and the fields are fixed-width so filling them changes no byte:
     wc -l =  403   wc -c =  050887   md5sum(head -n -3) = 803fed996063cfcb124c734cf65fc79e -->
