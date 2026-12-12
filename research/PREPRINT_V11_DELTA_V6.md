# Preprint v11 — Appendix R, delta 6: round 33 absorbed

**Lane:** F10, round 34 (paper / delta). **Owned file:** this one, created. No other file touched, renamed, edited or run. **Snapshot:** `2026-12-10 13:00 +08:00`, `release/v0.1-2026-12-08`.
**Predecessor:** `research/PREPRINT_V11_DELTA_V5.md` (493 lines, md5 `044b807ce4cf`), whose §0–§9 skeleton, scope tags, citation-key style and Σ discipline are carried forward verbatim in *shape* and
**recomputed in every number**.

**What this is.** Ten round-33 rows — **seven gated `.lean` modules**, **two tools**, **one paper artifact** — each with a quartet: what it **proves in the kernel**, what it **licenses**, what it
**does not license**, and its **axiom profile**. Round 33 is the round in which the `7 → 8` cut-free doubling break became a *theorem* (`96` is a kernel `decide`, `172 ≠ 192` is a kernel
inequality), in which `S106`'s open conjunct was **closed by parity rather than refuted** (and closed *non-vacuously*, the failure mode that would have made it worthless), in which front B′'s
retirement was made **quantitative**, and in which four of the Lead's own briefs were shown **false** by the lanes that were sent to prove them.

**What it is not.** Not a release. **No front is closed. No `def : Prop` is proved. No family of Case I is proved** — families 16, 17, 18 and 19 are all still unproved, and §7 lists them as
such. `FAM18_TMIN` / `FAM19_TMIN` remain **extrapolations**; `cap86` / `cap96` remain **BFS-derived `[E]` evidence, not theorems**; `a296_cutFreeCountingObligation` (`C < 2`) is still open.
**No `.lean` was compiled, built, edited or run for this document; no `lake build`; no `SingleBlackEarly`/`SingleBlackFull`; no gate tool and no census script executed.** Verbs used: `wc`,
`stat`, `md5sum`, `grep`, `sed`, `ls`, `find`, and hand arithmetic.

---

## 0. Reading guide

### 0.1 Scope tags (unchanged since delta 1 §0.1)

`[K]` kernel theorem · `[K0]` kernel, axiom-free · `[KD]` kernel whose content is a finite `decide` · `[O]` open `def … : Prop` · `[E]` external computation, outside the kernel · `[?]`
self-reported with no archived log · `[N]` no artifact. **`def : Prop` is never a theorem**, counted by the arity-aware pattern `^\s*(noncomputable )?def +\w+.*: *Prop` (delta 2 §0.1), with the
nullary-only count printed beside it (§8.2). Round 33 has **seven** arity-aware `def : Prop`, **five** of them nullary, and **two of those five assert nothing at all** (`:= True`, `[CI97]`:208,
`:212`) — the round that made explicit that a bare `def : Prop` can be **not** an obligation at all. `private` declarations: **0** in all seven modules.

### 0.2 Citation key and the Σ spine (recomputed this wake, not copied)

| key | module | md5 (12) | lines | bytes | thm | prints | `def:Prop` (all / bare) | `[]` | `choice` |
| :--- | :--- | :--- | ---: | ---: | ---: | :-: | :-: | :-: | :-: |
| `[S110]` | `persist-b/S110CandidateGeomDriveConjunct` | `b1d76523172a` | 446 | 19,807 | 43 | 43 | 1 / 0 | 9 | 0 |
| `[S111]` | `persist-b/S111LayerTableShiftOrbit` | `acc15488685d` | 267 | 12,546 | 14 | 14 | 0 / 0 | 7 | 0 |
| `[A302]` | `persist-a-width/A302CutFreeDoublingBreak` | `3aaeeba697da` | 533 | 24,544 | 36 | 36 | 2 / **1** | 6 | 0 |
| `[A303]` | `persist-a-width/A303CutFreeAsymptoticRatio` | `98a6f6692ff3` | 676 | 30,832 | 41 | 41 | 0 / 0 | 3 | 0 |
| `[BP147]` | `persist-bprime/BP147PortVoltageNoSublinear` | `51809aed4305` | 433 | 19,409 | 23 | 23 | 0 / 0 | 3 | 0 |
| `[R143]` | `persist-c/Round143RankUsedBlankUnbounded` | `4b552b20d2f1` | 315 | 13,812 | 15 | 15 | 2 / 2 | 10 | 0 |
| `[CI97]` | `persist-d/CaseI97BandOneNoSelfLoop` | `fb24175f72a7` | 231 | 9,688 | 13 | 13 | 2 / 2 | 3 | 0 |
| **Σ** | — | — | **2,901** | **130,638** | **185** | **185** | **7 / 5** | **41** | **0** |

**Every cell in this table is 实测 (measured this wake by this lane)**, per §8.1's exact commands. `thm = prints` in all seven rows, so there is **no** `[A300]`-style
theorems-versus-defs gap this round: every `#print axioms` line names a `theorem`. The Σ is **2,901 lines / 185 theorems / 41 zero-axiom / 0 `Classical.choice` / 7 arity-aware `def:Prop`
(5 nullary)** — the same five numbers the round-33 closeout states, independently reproduced (§8.4).

### 0.3 The archive: round 33 **has** a gate-log directory, and it is complete

`ls -d research/gate-logs-2026-12-10-round*` returns `round28/29/30/31/33/34` — **no `round32`** (delta 5 §0.3's defect, still unfixed by design: a missing archive is named, not backfilled) and
**`round33` present with exactly 7 `.lean.log` files** (`A302…`, `A303…`, `BP147…`, `CaseI97…`, `Round143…`, `S110…`, `S111…`), one per Lean lane. All **28 axiom-family cells** in §8.2
(`[]` / `propext` / `Quot.sound` / `choice` × 7 modules) come from those durable logs, not from `/tmp`: this is the first round since round 31 whose axiom cells are re-countable from bytes
inside the repository. `round34/` already exists with a `README.md` placed there *before* dispatch (mtime `12:53`), so round 34 cannot repeat the round-32 gap either.

### 0.4 The two tools and the one paper artifact

| key | path | md5 (12) | lines | bytes | tier |
| :--- | :--- | :--- | ---: | ---: | :--- |
| `[GATE33]` | `scripts/gate_round33.py` | `358a335f98ff` | 2,188 | 96,655 | tool |
| `[GATE33DOC]` | `research/GATE_TOOL_ROUND33.md` | `eed18b333ab9` | 1,123 | 82,497 | tool report |
| `[F9C33]` | `scripts/fam_census_round33.py` | `ddf905024d65` | 1,371 | 59,741 | `[E]` |
| `[F9-33]` | `research/F9_ROUND33.md` | `377d561f5815` | 414 | 21,273 | `[E]` |
| `[D5]` | `research/PREPRINT_V11_DELTA_V5.md` | `044b807ce4cf` | 493 | 49,796 | paper |
| ref | `scripts/gate_round32.py` | `ab54e092a546` | 1,696 | 74,647 | unchanged |

`[GATE33]`'s manifest is the **round-31** archive; its round-32 `--archive-check` answer is `MISSING_LOG=7`, which is the *correct* answer and the point of the lane. **`[GATE33DOC]`'s md5 does not
match the round-33 record's** (`eaa0ad1e3211…` there, `eed18b333ab9…` on disk, both 1,123 lines): recorded in §8.5 as a record-versus-bytes divergence, not silently reconciled.

---

## 1. What round 33 is

Ten lanes, **one layer deeper on every front**, all `pi` DeepSeek (`aeon/deepseek-v4-pro` ×7 and `aeon/deepseek-flash` ×3), **zero Codex**, **zero `antigravity` subagents**, all on disjoint owned
filenames with one `.summary` each, all gated by the Lead on **bytes** and not on self-reports. The gate is the six-part one: `EXIT=0`, `printed == total`, `sorryAx`-in-log `= 0`, `ofReduceBool`
`= 0`, `trustCompiler` `= 0`, no custom `axiom`/`private theorem`/`native_decide` — **plus** an inhabited witness.

**Result: 10/10 PASS**, Σ **185 theorems / 41 axiom-free / 2,901 Lean lines**, every md5 byte-stable across the Lead's own compiles, and **`Classical.choice` = 0 in all seven modules** — the
round-32 `[CI96]` pattern (18 choice rows via `omega` over `Int`) does **not** recur: `[CI97]` is the round's only `Int`-valued module and its log contains **zero** `Classical.choice` lines, while its
own eleven `omega`-discharged interval goals stay axiom-light (log-verified, §8.2). I record the observation, not a mechanism — the log settles the count, not the reason.

**The shape of the round, in one line:** three measurements were promoted to kernel theorems (`L = 7 → 96`, the band-1 no-self-loop, blank's first-6/first-7 horizons), the `Q`-retirement was made **quantitative**, one open conjunct was **closed**
(`S106`'s parity/drift conjunction at `P ≡ 2 mod 4`), one front stayed **retired but became quantitative** (B′), one front got a **clean negative** (C's linear bound), and **four of the ten Lead
briefs were mathematically wrong** — every one of them caught by the lane that was told to prove it, none of them entering a proof (§6).

---

## 2. The round-33 delta: ten rows, ten quartets

Rows L1–L7 are the seven gated modules, L8–L9 the tools, L10 the paper artifact. **Each row carries exactly one LICENSES / DOES-NOT-LICENSE pair**, and every claim in either half ends in a
`file:line` citation that this lane re-`grep`-ed against the statement it names (§2.1 lists them all in one place so a reader can spot-check the pair directly).

### L1 `[S110]` — `S110CandidateGeomDriveConjunct` (446 ls · `b1d76523172a`)

**PROVED (kernel).** `s110_drift_nonzero_residue2` (`:226`): for **every** `w`, `P % 4 = 2 → wordDrift P w ≠ (0,0)` — the `x`-coordinate is a sum of `P/2` signed `±1`s with parity
`(P/2) % 2 = 1`, hence nonzero (`s110_wordPos_x_mod2`, `:210`). `s110_candidateGeom_iff_odd_residue2` (`:278`): at `P % 4 = 2`, `candidateGeom P w = true ↔ countTrue w P % 2 = 1`, **both
directions**; `s110_candidateGeom_popcount_odd` (`:249`) and `s110_candidateGeom_of_residue2_odd` (`:266`) are its two halves, with `s110_heading_north_of_residue2_odd` (`:243`) feeding the
sufficiency half from the heading equation (`s110_heading_north_iff`, `:113`). `s110_candidateGeom_forces_even_P` (`:289`) re-derives "`P` even" locally. The drift conjunct is a **definition**,
not an assumption: `s110_driftPhase` (`:138`) with `s110_driftPhase_iff_driftConj` (`:149`), and `s110_candidateGeom_implies_driftPhase` (`:156`) proves the *implied* direction. Inhabited witnesses on both live classes:
`s110_truth_2842_24` (`:353`), `s110_witness_residue0` (`:381`), `s110_witness_residue2` (`:390`) — but **none of those three is axiom-free**. The module's nine `[]` rows are `:78`, `:81`, the four
`_mod4` evaluations, the two residue-0 negatives (`:344`, `:347`) and `s110_truth_zero_24` (`:364`), so citing a residue-2 witness as `[K0]` would be wrong.

**LICENSES** — conditional on the fixed `S87`/`S100` definitions: at `P % 4 = 2` parity is **necessary and sufficient** for `candidateGeom` (`:278`), the sufficiency being non-vacuous
*because* `:226` holds for all `w` on that class; on **every** `P`, odd `P` is impossible (`:289`); and "drift forces something here" is a **structural** fact, not a case check.

**DOES NOT LICENSE** — **sufficiency at `P % 4 = 0`**: `(24, all-false)` shows **even** popcount is not sufficient there (`s110_eval_zero_candidateGeom_false`, `:344`, plus the vacuous-truth row `:364`), and
`:289` only ever gives necessity on that residue. Nor the phase
conjuncts (`phaseOk`, `checkConsistentWord`, `prunePrefix`, `survivorComplete`) — untouched. Nor `S87.survivorComplete 24 12` or `∀ w, ¬ ConsistentWord 24 w`. Nor any exponential reduction:
parity removes **one factor** from the `2^P` enumeration, never the exponent. Nor any trajectory, drift-over-time or highway claim: this is a filter on a static word.

**AXIOM PROFILE** — `[]` **9** · `[propext]` **18** · `[propext, Quot.sound]` **16** · `choice` **0** · custom axiom **0** · `sorryAx` **0**.

### L2 `[S111]` — `S111LayerTableShiftOrbit` (267 ls · `acc15488685d`)

**PROVED (kernel).** `s111_shift_compose` (`:104`): `s100_dirOf (n+m) = s100_iter right m (s100_dirOf n)` — the composition law lives at the **iteration** level, and the Lead's requested
`dirOf (n + dirOfArg m)` shape holds **only** for `dirOfArg m := m % 4` (`s111_shift_compose_dirArg`, `:116`). `s111_layerTable_additive` (`:125`, re-derived — `S109`'s `.olean` absent);
`s111_orbit_closed` (`:137`): `(P, c) ↦ (P+4k, c+2j)` leaves the layer table invariant, with 8 concrete orbit points covering all `4 × 2` residue classes (`:148`). `s111_diagonal_minimal`
(`:201`): the diagonal `3n` has period 4 **and** periods 1 and 2 are excluded by closed witnesses (`:186`, `:194`), so minimality is two-sided. `s111_shift_not_free` (`:224`) and
`s111_shift_not_injective` (`:232`): `dirOf 0 = dirOf 4 = north` with `0 ≠ 4`.

**LICENSES** — conditional: shift-composition at the iteration level; orbit closure under `4Z × 2Z`; **the diagonal's true minimal period is 4**; and — the load-bearing one — **a shift does not
determine a direction** (`:232`), so any argument that folded the layer table by treating the shift as injective is now formally unavailable.

**DOES NOT LICENSE** — any count, parity, density or filter law: this is `Direction`-valued bookkeeping plus a prefix count. Nor "`2c` is inert" (`:125` says additive, not inert). Nor any
minimality for the *full* layer table beyond the diagonal's 4 — the 8-point table is a `decide` over 8 chosen images, not a completeness theorem. Nor "the orbit is a bijection": `:232` is a
collapse, the opposite of a bijection. Nor drift/phase, `S87.survivorComplete 24`, or any Front-A statement.

**AXIOM PROFILE** — `[]` **7** · `[propext]` **0** · `[propext, Quot.sound]` **7** · `choice` **0**.

### L3 `[A302]` — `A302CutFreeDoublingBreak` (533 ls · `3aaeeba697da`)

**PROVED (kernel).** **The break, both sides.** `a302_L7_count` (`:53`): `|cutFree 5 7| = 96`, a single `decide` over 128 words — this is the point delta 5 §5.2 carried as `[E]`, now `[KD]`.
`a302_doubling_breaks_at_seven` (`:60`): `|cutFree 5 8| ≠ 2 · |cutFree 5 7|` (`172 ≠ 192`). `a302_doubling_holds_six_to_seven` (`:66`): `96 = 2 · 48`, so **`7 → 8` is the unique break on
`6..8`**. `a302_doubling_holds_from_eight` (`:215`) and `a302_cutFree_count_from_eight` (`:221`) re-derive append-doubling for `L ≥ 8` locally (`A301`'s `.olean` was absent), on the back of
`a302_cutFreeBelowDec_push` (`:173`). **Structure.** `a302_half_width_L6` / `_L7` (`:291`, `:300`) give the odd-half `3` and even-half `4` at `L = 7`; `a302_k4_inactive_L7` (`:367`) proves
the width-4 window is **vacuously unmatched for every** `L = 7` word, while `a302_k4_matched_L8` (`:390`, `11110000`) and `a302_k4_omitted_L8` (`:397`, all-false) give the **live two-sided
pair** at `L = 8`. `a302_ratio_at_break` (`:405`): `172 · 96 < 96 · 192`.

**LICENSES** — conditional on the fixed `a296` transport: the doubling break is **located and two-sided** (`96` and `172 ≠ 192` both kernel), the mechanism is **named** (width-4 window vacuous
below 8, live from 8, with witnesses on both sides), and the ratio at the break is strictly below 2 (`:405`).

**DOES NOT LICENSE** — **`C < 2`**: `a302_C_lt_2_not_licensed` (`:488`) is a bare `Prop` that is never asserted and that is, for this transport, **false at `n = 5`** (the density of
`cutFree 5 L` is exactly `43/64`, so no `a/b < 2` can dominate it as `L → ∞`). Nor the `L ≤ 7` **equality** `2^L − 2^(L−2)` as a theorem: the closed form here is proved **only for `L ≥ 8`**
(`:221`), and below 8 only `L = 7`'s point (`:53`) and the `6 → 7` ratio (`:66`) are kernel — `L = 4, 5` remain `[E]`. Nor "the census numerals are axiom-free": of `:53`/`:60`/`:221` **none** appears in the six `[]` rows
(§8.2), so `96` and `172 ≠ 192` carry `{propext, Quot.sound}` — unlike `[A300]`'s data `def`s, they are *theorems with axioms*, and calling them `[K0]` would be wrong. Nor any trajectory claim.

**AXIOM PROFILE** — `[]` **6** (`a302_toList_length`, `a302_toBlock_eq`, `:383`, `:390`, `:397`, `a302_ratio_at_break`) · `[propext]` **11** · `[propext, Quot.sound]` **19** · `choice` **0**.

### L4 `[A303]` — `A303CutFreeAsymptoticRatio` (676 ls · `98a6f6692ff3`)

**PROVED (kernel).** **The ratio is exactly 2, as a constant.** `a303_ratio_eventually_two` (`:212`) `len(L+1) = 2·len(L)` for `L ≥ 8`; `a303_ratio_is_two` (`:238`) states it as
`∃ r, r = 2 ∧ ∀ L ≥ 8, …` — a **constant**, not a limit. `a303_cutFree_count_general` (`:248`) re-derives `172·2^(L−8)`; `a303_density_eventually_exact` (`:266`) gives `64·len = 43·2^L`
cross-multiplied (`64·172 = 43·256 = 11,008`); `a303_density_exact_iff_plateau` (`:285`) proves the two forms **equivalent**, so a reader cannot be told they disagree; `a303_density_converges`
(`:294`) is the `∃ C = 43` spelling. **The transient.** `a303_len7` (`:305`) `= 96` (kernel), `a303_transient_ratio_L7_L8` (`:312`) `172·96 < 96·192`,
`a303_ratio_L7_L8_strict` (`:318`) `172 < 2·96`. **The pinch, in the correct form.** `a303_pinch_sharp` (`:579`): `2^(L−1) ≤ len ≤ 3·2^(L−2)` for every `L ≥ 4`, from
`a303_cutFree_lower_bound` (`:555`) and `a303_cutFree_upper_bound` (`:534`); `a303_pinch_L8_not_tight` (`:587`): `172 < 192`. Inhabited witnesses at `L = 8` and `L = 12`, cut-free and
non-cut-free each (`:595`, `:602`, `:614`, `:621`).

**LICENSES** — conditional: the density is **exactly `43/64` for every `L ≥ 8`**, re-derived on a path independent of `A301`'s `.olean`; the ratio is a constant 2 from `L = 8` on; the census is
pinched into `[1/2, 3/4]` with the correct upper end `3·2^(L−2)`, and the upper end is **strictly** non-tight at `L = 8`.

**DOES NOT LICENSE** — **`C < 2`**: the file's own header (`:55`–`:56`) says the obligation is untouched and needs a *different, richer* word→block map. Nor "`L = 6` is the only tight point over
all `L`" — `:587` is `L = 8` only. Nor the `L ≤ 7` **equality** `2^L − 2^(L−2)` as a theorem: `:305` is the single point `L = 7`; `L = 4, 5` remain `[E]`. Nor "the ratio *tends* to 2" — it *is*
2, and a limit-shaped sentence would understate a constant. Nor any trajectory/ant statement, nor any family.

**AXIOM PROFILE** — `[]` **3** (`a303_toList_length`, `a303_toBlock_eq`, `a303_transient_ratio_L7_L8`) · `[propext]` **10** · `[propext, Quot.sound]` **28** · `choice` **0**.

### L5 `[BP147]` — `BP147PortVoltageNoSublinear` (433 ls · `51809aed4305`)

**PROVED (kernel).** `bp147_Q_telescope` (`:132`): `Q w N` is the left fold of `±1` over `range N` (induction, from `bp147_Q_step`, `:107`); `bp147_Q_step_odd` (`:204`) with
`bp147_Q_parity_alternates` (`:213`, `Int` Euclidean `%`). **The vetoes.** `bp147_no_half_bound` (`:318`): `¬ ∀ w N, 2|Q| ≤ N` — kernel counterexample, all-black at `N = 4`. `bp147_no_constant_sublinear`
(`:330`): `∀ c, ∃ w N, c < |Q w N|` (all-black, `N = c+1`). `bp147_no_constant_sublinear_coeff` (`:345`): the slope form for `c < 1`. `bp147_no_constant_sublinear_requested_form_false`
(`:355`): the **literal** `∀ c, ∃ w N, c·N < |Q|` is **refuted**, using `bp147_Q_abs_le` (`:251`). `bp147_retirement_certificate` (`:375`): fiber equivalence ∧ `|Q| ≤ N` ∧ exact slack
`2·min(p, N−p)` (`bp147_Q_slack`, `:266`). Witnesses `Q = 0` at `N = 2`, `Q = N = 4`, `Q = −N = −4` (`:389`, `:395`, `:401`).

**LICENSES** — conditional: B′'s retirement is **quantitative on the sublinear axis** — no additive constant bounds `|Q|`, no slope `< 1` compresses it, and the naive `c·N < |Q|` demand is
*refuted* so a future lane cannot re-issue it; plus `Q`'s fibers are exactly popcount's (`:375`).

**DOES NOT LICENSE** — **any revival of B′**: retired, and this file strengthens the retirement. Nor `o(N)`, `tailVoltageSlack`, midpoint, highway. Nor the one-step `±1` law as new content
(`BP145`'s job; re-derived only because `BP145`/`BP146` ship no `.olean`). Nor "`Q` measures drift": `Q = N − 2p` re-encodes a prefix popcount and says nothing about position. And **the three
witnesses must not be demoted**: their docstrings say `(TIER: EVIDENCE)` at `:388`, `:394`, `:400` while all three are `decide`-closed **kernel** facts and all three are in the `[]` set (§6 L6 —
the round-32 `BP146` defect, repeated).

**AXIOM PROFILE** — `[]` **3** (all three witnesses) · `[propext]` **2** · `[propext, Quot.sound]` **18** · `choice` **0**.

### L6 `[R143]` — `Round143RankUsedBlankUnbounded` (315 ls · `4b552b20d2f1`)

**PROVED (kernel).** `r143_monotone_step` (`:95`): `rUsedUpTo s (N+1) = rUsedUpTo s N ∨ = rUsedUpTo s N + 1` for **every** state and horizon (re-derived; `Round141/142` `.olean`s absent);
`r143_nondecreasing` (`:108`) and `r143_nondecreasing_general` (`:113`). Two-point first-hit thresholds, **`[K0]`**: `r143_blank_threshold_six` (`:135`, `27 → 5 ∧ 28 → 6`) and
`r143_blank_threshold_seven` (`:143`, `29 → 6 ∧ 30 → 7`). `r143_no_step_two` (`:155`): the step is **never `+2`**, with the `+1` and `0` cases inhabited (`:165`, `:172`) and an explicit `+2`
counterexample at blank/27 (`:178`). Five `[K0]` rank witnesses (`:187`, `:193`, `:199`, `:205`, `:211`) and the synthesis `r143_master` (`:256`).

**LICENSES** — conditional: `blank` reaches rank **5 at `N = 23`**, **6 at `28`**, **7 at `30`**, **8 at `38`**, with firstness **proved** for ranks 4–7 (each a two-point pair) and only
*measured* for rank 8 (`:211` is a single point — §5.3); the step is never `+2` (a refutation, not an unproved gap); rank never drops.

**DOES NOT LICENSE** — **any linear lower bound**: `r143_blank_linear_lower_open` (`:227`, `∀ N, N/8 ≤ rUsedUpTo blank N`) and `r143_asymptotic_open` (`:242`) are bare `Prop`s, **never
asserted**, and the reason is stated correctly: a `0`/`+1` sequence can reach a finite rank and plateau forever, so neither the step law nor its monotonicity corollaries can produce a constant.
Nor firstness beyond the measured pairs; nor any threshold for a word outside `blank` (the four-word table is round 32's); nor "blank diverges" — that is the unformalised highway theorem.

**AXIOM PROFILE** — `[]` **10** = `r143_blank_threshold_{six,seven}` (`:135`, `:143`), `r143_step_by_one_witness` (`:165`), `r143_step_zero_witness` (`:172`), `r143_blank_step_not_two`
(`:178`), `r143_blank_witness_{four,five,six,seven,eight}` (`:187`, `:193`, `:199`, `:205`, `:211`) · `[propext]` **0** · `[propext, Quot.sound]` **5** · `choice` **0** — with `[CI97]`, the
round's cleanest profiles.

### L7 `[CI97]` — `CaseI97BandOneNoSelfLoop` (231 ls · `fb24175f72a7`)

**PROVED (kernel).** Self-contained (`0` imports, its own `Dir`, `a97 = 10t−1` `:44`, `b97 = 9t−1` `:47`, `k97` `:53`, `lam97` `:63`), semantics matching `CaseI95.k95`/`Structural34Q1.lamPQ`.
Band cuts `k97_r0..r3` (`:79`, `:82`, `:86`, `:90`), inversion `k97_eq1_ge` / `_le` (`:96`, `:104`), and the main theorem **`ci97_band1_succ_not_band1` (`:124`)**:
`4 ≤ t → k97 t L = 1 → k97 t (L + lam97 t d) ≠ 1` for **all four directions**, by `omega` on the band-1 interval. `ci97_band1_inhabited` (`:159`): `k97 4 35 = 1`, `S`-step → band 0,
`E`-step → band 2. `ci97_band1_keep_count_zero` (`:178`) counts the four abstract directions (`band1_keep_count`, `:168`) — **COUNTING, NOT COMPLETENESS**, as its own docstring says.

**LICENSES** — conditional on `k97`/`lam97` (which are `CaseI95`'s semantics, re-written locally): **band 1 has no band-1 successor**, for every `t ≥ 4`, every level, every direction, with a
heavily inhabited antecedent — this is precisely the first conjunct of `caseI95_step_open`, and it is *unsatisfiable*, which is why that obligation can never be proved (delta 5 §3(a), now a
theorem); and the band is **monotone in level** (`k97_mono`, `:118`).

**DOES NOT LICENSE** — **no family**: `caseI97_family18_unproved` (`:208`) and `caseI97_pred95_band1_defect_unfixed` (`:212`) are `def : Prop := True` and assert **nothing** (§6 R2). Nor
"single-band closure is a route to a family theorem" — `:124` kills that route. Nor any repair of `pred95`'s band-1-only defect. Nor a completeness claim for the 12-clause tables.
Nor "the enumeration is subsumed": the Lead's `722,596` tests are `4 × 180,649` direction-level pairs on **one** colour (§5.2), whereas F9's census is `8 × 180,649` over two colours; the
kernel theorem covers the *level* statement, not the coloured successor table.

**AXIOM PROFILE** — `[]` **3** (`a97_spec`, `b97_spec`, `ci97_band1_inhabited`) · `[propext]` **0** · `[propext, Quot.sound]` **10** · `choice` **0**.

### L8 `[GATE33]` — `scripts/gate_round33.py` + `GATE_TOOL_ROUND33.md` (2,188 ls)

**PROVED (kernel).** None — a tool, no proof content.

**LICENSES** — because it was **run**, not read: the round-32 archive gap is now **machine-named** rather than smoothed (`MISSING_LOG=7`, `ARCHIVE_CHECK_VERDICT=INCOMPLETE`, exit 1, `:827`–`:887`);
its self-test score is `passed/total` printed from two distinct expressions (`SELFTEST_PASS=67/67`, `:1809`) and its **mutants fire** (dropped zero-axiom row, `sorry` in code, declared `EXIT=1`,
unshaped log row); and the `def:Prop` convention question is now **printed rather than resolved silently** — `DEF_PROP_CONVENTION declared=… matched=ALL|BARE all=… bare=…` (`:1028`, `:1033`), which
is exactly the fix that makes `[A300]`'s `2` and `[S110]`'s `1` comparable.

**DOES NOT LICENSE** — **anything about round 33's mathematics**: the manifest is the round-**31** archive, so a round-33 delta must not borrow the tool's authority. Nor "`PASS` means the
mathematics was verified" — it means the log matches the source at this md5, with one axiom row per target and no `sorryAx`. Nor "`PARTIAL`/`WITNESS_ABSENT` means unproved" (delta 5 §1 L2). Nor
"the audit is complete": the tool audits **records**, never theorems, and its own AST audit reports `AST_SUBPROCESS_CALLS=0`, i.e. it cannot compile anything it judges.

**AXIOM PROFILE** — n/a (no `#print axioms` rows; the tool executes no Lean).

### L9 `[F9C33]` — `scripts/fam_census_round33.py` + `F9_ROUND33.md` (1,371 ls)

**PROVED (kernel).** None; self-declared `TIER: EVIDENCE … Nothing here enters the Lean trust base`.

**LICENSES** — because it was **run** (transcribed here, **not re-executed by me**: 转述, §8.3): cut-free counts `48, 96, 172, 344, 688, 1376, 2752, 5504, 11008, 22016, 44032` at `L = 6..16`
(`[F9-33]`:47) — `L = 15, 16` had **never** been enumerated by anyone; band-1 self-loops `= 0` over `1,445,192` (family 18) and `1,605,944` (family 19) tests, `3,051,136` combined
(`[F9-33]`:189–`:191`); a **live, graded** magnitude mutant at `721,808 / 1,445,192` (`[F9-33]`:229); and blank's first-6/7/8 `= 28 / 30 / 38` (`[F9-33]`:59), which agree with `[R143]`'s
kernel two-point theorems where those exist.

**DOES NOT LICENSE** — **any of it as a theorem.** Nor "the reverse-turn control proves liveness": it is a **dead control** (0 of 1,445,192 and 0 of 1,605,944) and the tool now *scores* it as a
**negative** control (`[F9C33]`:1249, "reverse-turn control is DEAD, not live"), with a second dead mutant disclosed at `:1133` (ev/od swap is a symmetry, so it cannot fire — it prints `172`
either way). Nor `t > 200`. Nor `FAM18_TMIN = 5` / `FAM19_TMIN` as family results: they are properties of the *full* table, and the published `CaseI95`/`CaseI96` clauses are band-1 only — both
remain **extrapolations** (§7 U2).

**AXIOM PROFILE** — n/a.

### L10 `[D5]` — `PREPRINT_V11_DELTA_V5.md` (493 ls · `044b807ce4cf`)

**PROVED (kernel).** None — a paper artifact.

**LICENSES** — a *reading of round 32*, and only that: round-32's seven modules carry **150** `#print axioms` rows over **2,952** lines with **37** zero-axiom and **18** `choice`
(`[D5]`:444), cross-checked as `37 + 29 + 66 + 18 = 150`; `43/64` was a theorem for `L ≥ 8` **before** round 33; family 18 was a **prefix**; and `caseI95_step_open` was already false as
literally stated (`[D5]`:329).

**DOES NOT LICENSE** — **any round-33 fact**: `[D5]` predates `[S110]`, `[S111]`, `[A302]`, `[A303]`, `[BP147]`, `[R143]` and `[CI97]`, so its Σ (2,952/150/37/18/6/144) is a **round-32** Σ
over a different module set and must never be quoted as round 33's (2,901/185/41/0/7). Nor any mathematical claim on its own authority: its own §7 offers exactly one sentence about round 32.

**AXIOM PROFILE** — n/a.

### 2.1 The ten pairs, in one table (so every citation is checkable at a glance)

| lane | LICENSES (cite) | DOES NOT LICENSE (cite) |
| :--- | :--- | :--- |
| `[S110]` | parity suffices at `P%4=2` (`:278`), non-vacuously (`:226`) | sufficiency at `P%4=0`; phase; `survivorComplete 24` (`:289` is necessity only) |
| `[S111]` | diagonal minimal period 4 (`:201`); shift not injective (`:232`) | any count/density law; orbit-as-bijection (`:232`) |
| `[A302]` | unique break `7→8` (`:60`, `:66`); mechanism (`:367` vs `:390`) | `C < 2` (`:488`, bare and false here); the `L ≤ 7` equality; `[K0]` status for the census numerals |
| `[A303]` | density exactly `43/64`, `L≥8` (`:266`); pinch `3·2^(L−2)` (`:579`) | `C < 2` (`:55`); `L≤7` equality; tightness beyond `L = 8` (`:587`) |
| `[BP147]` | no additive bound on `|Q|` (`:330`); literal form false (`:355`) | any B′ revival; `Q`-as-drift; witness demotion (`:388`) |
| `[R143]` | ranks 5/6/7/8 at `23/28/30/38` (`:135`, `:143`, `:211`) | linear bound (`:227`); asymptotics (`:242`) |
| `[CI97]` | band 1 has no band-1 successor, all `t≥4` (`:124`) | any family (`:208`, `:212` are `:= True`); `pred95` repair |
| `[GATE33]` | round-32 gap machine-named (`:887`); convention printed (`:1028`) | any round-33 math; `PASS` ≠ verified |
| `[F9C33]` | `L=15/16` first enumeration; 3,051,136 tests, 0 loops (`[F9-33]`:189) | theorem status; reverse-turn liveness (`[F9C33]`:1249) |
| `[D5]` | round-32 Σ only (`[D5]`:444) | any round-33 fact; its Σ as this Σ |

### 2.2 Verbatim signatures (so every cell above is checkable)

```
[S110] s110_drift_nonzero_residue2 (P) (w) (hP : P % 4 = 2) : wordDrift P w ≠ (0, 0)   -- :226
       s110_candidateGeom_iff_odd_residue2 (P) (w) (hP : P % 4 = 2) :
         S87.candidateGeom P w = true ↔ s100_countTrue w P % 2 = 1                     -- :278
       def s110_driftPhase (P) (w) : Prop := …        (definitional; iff at :149)      -- :138
[S111] s111_shift_compose (n m) : s100_dirOf (n+m) = s100_iter right m (s100_dirOf n)   -- :104
       s111_diagonal_minimal : (∀ n, dirOf (3*(n+4)) = dirOf (3*n)) ∧
         (∃ n, dirOf (3*(n+1)) ≠ dirOf (3*n)) ∧ (∃ n, dirOf (3*(n+2)) ≠ dirOf (3*n))   -- :201
       s111_shift_not_injective : ¬ Function.Injective s100_dirOf                      -- :232
[A302] a302_L7_count : (a296_cutFreeList 5 7).length = 96                              -- :53
       a302_doubling_breaks_at_seven :
         (a296_cutFreeList 5 8).length ≠ 2 * (a296_cutFreeList 5 7).length              -- :60
       a302_k4_inactive_L7 (w : a296_Word 7) : a296_prefixMatchedDec 4 w = false        -- :367
       def a302_C_lt_2_not_licensed : Prop := …                                          -- :488, BARE, never asserted
[A303] a303_ratio_is_two : ∃ r, r = 2 ∧ ∀ L, 8 ≤ L → len (L+1) = r * len L              -- :238
       a303_density_eventually_exact (L) (hL : 8 ≤ L) : 64 * len L = 43 * 2 ^ L         -- :266
       a303_pinch_sharp (L) (hL : 4 ≤ L) : 2^(L-1) ≤ len L ∧ len L ≤ 3 * 2^(L-2)        -- :579
       a303_pinch_L8_not_tight : (a296_cutFreeList 5 8).length < 3 * 2 ^ (8 - 2)        -- :587
[BP147] bp147_Q_telescope (w) (N) : bp143_Q w N = bp147_Q_sum w N                        -- :132
        bp147_no_constant_sublinear (c : Nat) : ∃ w N, c < |bp143_Q w N|                 -- :330
        bp147_no_constant_sublinear_requested_form_false :
          ¬ ∀ c, ∃ w N, c * N < |bp143_Q w N|                                            -- :355
        bp147_retirement_certificate (N) : (fibers) ∧ (|Q| ≤ N) ∧ (slack = 2·min(p,N-p)) -- :375
[R143]  r143_monotone_step (s) (N) : rUsedUpTo s (N+1) = rUsedUpTo s N
                                     ∨ rUsedUpTo s (N+1) = rUsedUpTo s N + 1             -- :95
        r143_blank_threshold_six : rUsedUpTo blank 27 = 5 ∧ rUsedUpTo blank 28 = 6       -- :135
        r143_blank_threshold_seven : rUsedUpTo blank 29 = 6 ∧ rUsedUpTo blank 30 = 7     -- :143
        def r143_blank_linear_lower_open : Prop := ∀ N, N / 8 ≤ rUsedUpTo blank N        -- :227, BARE
        def r143_asymptotic_open : Prop := ∀ k, ∃ N, k ≤ rUsedUpTo blank N               -- :242, BARE
[CI97]  def k97 (t L : Int) : Nat := (if L ≤ 9t-2 then 0 else if L ≤ 18t-3 then 1 …)    -- :53
        def lam97 (t) (d) : Int := (E: 10t-1 | N: 9t-1 | W: -(10t-1) | S: -(9t-1))       -- :63
        ci97_band1_succ_not_band1 (t L : Int) (d : Dir) (ht : 4 ≤ t) (hk : k97 t L = 1) :
          k97 t (L + lam97 t d) ≠ 1                                                      -- :124
        ci97_band1_inhabited : k97 4 35 = 1 ∧ k97 4 (35 - 35) = 0 ∧ k97 4 (35 + 39) = 2  -- :159
        ci97_band_lipschitz_strong_false : ¬ (∀ t L d, 4 ≤ t → |Δband| ≤ 1)             -- :193
        def caseI97_family18_unproved : Prop := True                                     -- :208, NO CONTENT
        def caseI97_pred95_band1_defect_unfixed : Prop := True                           -- :212, NO CONTENT
```

---

## 3. The four refuted claims at full strength

Round 33's most valuable output is negative: **four statements the Lead asked lanes to prove are false**, and in three cases the lane proved *the refutation* instead of quietly weakening the task.

### 3(a) The `A303` pinch upper bound — the brief's own sentence contradicted itself

The brief asked for `2^(L−1) ≤ len(L) ≤ 3·2^(L−1)`, i.e. density `≤ 3/2`, **in the same sentence** that quoted the `[1/2, 3/4]` interval. `A299`'s bound is `4·len ≤ 3·2^L`, which is
`len ≤ 3·2^(L−2)` — a factor of two smaller. The lane proved the coherent form (`:579`) and **refused** to state the incoherent one; the strictness at `L = 8` is
`172 < 3·2^6 = 192` (`:587`). Note the bound *is* tight at `L = 6`: `48 = 3·2^4`, which is why `[A301]`'s `a301_L6_unique_tight` had to restrict uniqueness to `{6,8}` — and why an
upper bound written with `L−1` would have made `L = 6` look slack when it is not.

### 3(b) `BP147` — "no constant sublinear bound" is false in the form the brief demanded

The brief's literal demand was `∀ c, ∃ w N, c·N < |Q w N|`. With `|Q| ≤ N` (`:251`) the case `c = 1` requires `N < |Q| ≤ N`, i.e. `N < N`. The lane shipped the **kernel refutation** of that
form (`:355`) plus the two true neighbours: the additive form `∀ c, ∃ w N, c < |Q|` (`:330`) and the slope form for `c < 1` (`:345`). The mathematics is trivial; the point is procedural —
a false brief answered with a true theorem *and* a named refutation is strictly better than a false brief answered with a silently weakened hypothesis, which is the one way this lane class
can be faked.

### 3(c) The `F9` reverse-turn liveness control — a control that cannot move

The brief asked for a reverse-`turn` mutant to demonstrate the band-1 counter is live ("confirm the count is no longer 0"). **It is structurally impossible for it to fire.** The census
quantifies over all four headings and both colours, and `turn(c, ·)` is a bijection of the heading set for each colour, so reversing the turn table merely **permutes** the eight
`(colour, heading)` pairs; the multiset of successor increments `{+a, +a, +b, +b, −a, −a, −b, −b}` is invariant. Measured: `0 / 1,445,192` and `0 / 1,605,944`. The lane printed the dead
control in a "dead-control ledger" instead of claiming liveness, and substituted a **live, graded** mutant on the increment magnitudes (`(b, 1, −b, −1)`) giving `721,808 / 1,445,192` — neither
0 nor total. `[F9C33]` now **scores** the dead one as a negative control (`:1249`) and discloses a second dead mutant (`:1133`, ev/od swap is a symmetry, so it prints `172` either way). This
is the second round in a row in which one of the Lead's anti-fitting checks was itself unfit, which is why it became a standing rule (§6 R1).

### 3(d) The `[CI97]` Lipschitz suggestion — false in **both** forms offered

The brief offered `|k97 t (L+m) − k97 t L| ≤ 1` **or** the weaker `k97 t L = 0 → k97 t (L+m) ≤ 1`. Both are false.
*Form 1* (`:193`): at `t = 4`, `L = 34` (`9t−2 = 34`, so band 0) an `E`-step adds `10t−1 = 39` and lands at `73`, which is `≥ 18t−2 = 70` and `≤ 27t−4 = 104` — **band 2**. The band jumps
by **2**, not 1, and the file proves the negation by `decide` on the closed numeral.
*Form 2*: the same construction fires from band 0 at `(t, L, dir) = (4, 31, E)`, `(4, 32, E)`, `(4, 33, E)`: `31 + 39 = 70`, `32 + 39 = 71`, `33 + 39 = 72`, all in band 2 while `L ≤ 34` is
band 0. I re-checked those three by hand from `k97`'s cut list; the Lead's sweep reports **1,764** violations total (转述 — I did not re-run it).
The true statement substituted is `k97_mono` (`:118`): the band is **monotone in level**, not Lipschitz in the step. That is the honest replacement, and it is what makes `:124` provable.

---

## 4. What round 33 adds

1. **The `7 → 8` break is a theorem on both sides.** `96` and `172 ≠ 192` are kernel (`[A302]`:53, `:60`), `96 = 2·48` pins `6 → 7` (`:66`), so "unique break" is no longer a measurement with
   a mechanism (delta 5 §5.3's third unwritten item is **written**). A303 adds the ratio as a **constant 2** for `L ≥ 8` (`:238`), not a limit.
2. **Front B's open conjunct is closed, by parity, non-vacuously.** At `P % 4 = 2`, `candidateGeom ⟺ odd popcount` (`[S110]`:278), with the drift conjunct *automatically* true there
   (`:226`, all `w`) and a live constraint elsewhere — so the closure is not a tautology. Necessity holds for every `P` (`:289`); sufficiency only on residue 2.
3. **The layer table is ordered by its orbit, and the shift is formally not injective** (`[S111]`:201, `:232`) — the algebraic half that `[S109]` left as a 6-conjunct bundle now has a
   minimality statement (diagonal period 4) and a *negative* one (shift ⇒ direction is unavailable).
4. **Front B′ is retired quantitatively, not revived** (`[BP147]`:330, `:345`, `:355`, `:375`). The interesting content is the refutation: the strongest naive statement is false.
5. **Front C gets a clean negative plus three new measured points** — ranks 6, 7, 8 at `28, 30, 38` (`[R143]`:135, `:143`, `:211`) — and two bare `Prop`s that stay bare (`:227`, `:242`). No linear lower bound follows from a `0`/`+1` step law; firstness for ranks 4–7 is
   kernel, rank 8's firstness is measured.
6. **Front D's single-band closure route is dead, in the kernel** (`[CI97]`:124), which is the sharpest possible statement of why `caseI95_step_open` can never be proved — and families 18/19
   stay unproved, now with a *reason* rather than a hope.
7. **The audit layer learns to fail loudly and to print its convention** (`[GATE33]`:887, `:1028`). Round 33's own cost is a stale md5 in its record (§8.5) and, for the first round in
   four, **no archive gap**.

---

## 5. Every round-33 number: theorem, or measurement?

### 5.1 Cut-free census, `L = 6..16`

| `L` | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
| :--- | -: | -: | -: | -: | -: | -: | -: | -: | -: | -: | -: |
| `len` | 48 | **96** | 172 | 344 | 688 | 1376 | 2752 | 5504 | 11008 | 22016 | 44032 |
| tier | `[K]` (import) | **`[KD]`** | `[K]` (import) | `[E]` | `[E]` | `[E]` | `[E]` | `[E]` | `[E]` | `[E]` | `[E]` |

`L ≥ 8` is a **law** in `[K]` (`[A303]`:248), so the `[E]` cells are *corroboration of a theorem*, not its source. Arithmetic I re-did by hand: `172·2^(15−8) = 22,016`,
`172·2^8 = 44,032`, `172·2^6 = 11,008 = 43·2^8` (the cross-multiplication), `2^6 − 2^4 = 48`, `2^7 − 2^5 = 96`. The `[E]` cells are 转述 from `[F9-33]`:47 and the Lead's independent sweep.

### 5.2 Band-1 transition counts — all three are arithmetic, and they agree

| count | value | factorisation | who |
| :--- | -: | :--- | :--- |
| round-32 enumeration | 126,560 | `8 · Σ_{t=4}^{59}(9t−1) = 8·15,820` | Lead, `[E]`, no script |
| `[CI97]`'s band-1 tests | 722,596 | `4 · 180,649 = 4 · Σ_{t=4}^{200}(9t−1)` | Lead / P7 lane, `[E]` (I re-did the arithmetic) |
| `[F9C33]` family 18 | 1,445,192 | `8 · 180,649` | `[E]`, 转述 |
| `[F9C33]` family 19 | 1,605,944 | `8 · 200,743 = 8 · Σ_{t=4}^{200}(10t−1)` | `[E]`, 转述 |
| both | 3,051,136 | `8 · 381,392` | `[E]`, 转述 |

`Σ_{t=4}^{200} t = 20,094`, so `Σ(9t−1) = 9·20,094 − 197 = 180,649` and `Σ(10t−1) = 10·20,094 − 197 = 200,743`. **The three counts are therefore mutually consistent by hand
arithmetic** — the difference between `[CI97]`'s `722,596` and `[F9C33]`'s `1,445,192` is exactly the colour factor `2`, and `3,051,136 / 126,560 = 24.11×`. That consistency is worth more
than either enumeration: an `[E]` count whose factorisation is checkable is corroboration; one whose is not is a rumour.

### 5.3 `blank`'s first-hit ladder

| rank `k` | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| :--- | -: | -: | -: | -: | -: | -: | -: | -: |
| first `N` | 4 | 8 | 13 | **15** | **23** | **28** | **30** | **38** |
| firstness proof | `[E]` | `[E]` | `[E]` | `[K0]` `:187` | `[K0]` `:193` | `[K0]` `:135` | `[K0]` `:143` | **`[E]`** |

Ranks 4–7 are **two-point** theorems (`rUsedUpTo blank (T−1) = k−1 ∧ rUsedUpTo blank T = k`), so firstness is kernel for them. **Rank 8 is not**: `r143_blank_witness_eight` (`:211`) asserts
only `rUsedUpTo blank 38 = 8`; "no earlier `N` reaches 8" needs `rUsedUpTo blank 37 = 7`, which is written in a docstring (`:84`) and **not** asserted as a theorem. So "first-8 = 38" is
measured, not proved — the same "firstness is a two-line corollary nobody wrote" class delta 5 §5.3 flagged, and it must not be quoted as `[K]`.

### 5.4 Numbers that are **not** theorems

| number | where | tier | why |
| :--- | :--- | :--- | :--- |
| `22016`, `44032` at `L = 15, 16` | `[F9-33]`:55 | `[E]` | never enumerated by anyone before round 33; corroborate `[A303]`:248 |
| `1,445,192 / 1,605,944 / 3,051,136` | `[F9-33]`:189 | `[E]` | `[CI97]`'s kernel theorem covers levels, not the coloured successor table |
| `721,808` live-mutant loops | `[F9-33]`:229 | `[E]` | a sensitivity check, not a claim about families |
| `FAM18_TMIN = 5`, `FAM19_TMIN` | `research/F9_ROUND31.md`, `[F9-33]` | `[E]` | property of the **full** table; published clauses are band-1 only |
| `cap86`, `cap96` | family-17 BFS | `[E]` | BFS-derived; `cap96` enters `[CI96]` only as a bound, never as a theorem |
| zero-drift word counts `36` (`P=8`), `400` (`P=12`) | Lead's `#eval`, round 33 | `[E]` | not in any module; they are the *contrast* that makes `[S110]`'s collapse specific |
| `SELFTEST_PASS=67/67`, `MISSING_LOG=7` | `[GATE33]` runs | tool | record audit only |
| `SELFTEST_PASS=66/66` | `[F9C33]` run | `[E]` | self-test of an evidence tool |

---

## 6. LEAD-PROSE-CORRECTIONS (round 33)

Six rows: **four Lead briefs that were mathematically wrong** (L1–L4), **one line-count errata that had survived two tables** (L5), and **one docstring tier defect that repeated round 32's**
(L6). The bytes win in every row. **F10-6** marks rows found here.

| # | 原句 (as written) | 错在哪 | 更正 | 谁发现 |
| :-: | :--- | :--- | :--- | :--- |
| L1 | P4 brief: pinch `2^(L−1) ≤ len ≤ 3·2^(L−1)` | density `≤ 3/2` contradicts the `[1/2, 3/4]` quoted in the same sentence; `A299` gives `4·len ≤ 3·2^L` | `len ≤ 3·2^(L−2)`; kernel at `[A303]`:579, strict at `L=8` (`:587`) | P4 lane; §3(a) |
| L2 | P5 brief: `∀ c, ∃ w N, c·N < |Q|` | **false for every `c ≥ 1`** given `|Q| ≤ N`: `c = 1` demands `N < N` | additive form `∀c ∃wN, c < |Q|` (`:330`) + slope `c<1` (`:345`) + **kernel refutation** of the literal form (`:355`) | P5 lane; §3(b) |
| L3 | F9 brief: reverse-`turn` mutant must show liveness | reversal permutes the eight `(colour, heading)` pairs, so the increment multiset is invariant — it **cannot** fire | reported as a **dead control**; live magnitude mutant `(b,1,−b,−1)` → `721,808/1,445,192`; dead one now a **NEG** self-test (`[F9C33]`:1249) | F9 lane; §3(c) |
| L4 | P7 brief: `|Δband| ≤ 1`, else `k=0 → succ ≤ 1` | **both false**: band jumps by 2 at `(t,L)=(4,34)` and from `(4,31..33)` | `k97_mono` (`:118`), monotone in level; `ci97_band_lipschitz_strong_false` (`:193`) records the refutation | P7 lane; §3(d) |
| L5 | round-32 closeout **and** round-33 byte-verification: `BP146` is **287 lines** | `wc -l` = **248**; `287` is **`BP145`'s** count (`scratch-codex/persist-bprime/BP145PortVoltageSlackBound.lean`, 287). The wrong number was copied into **two** tables, so it would have propagated through every future ledger | **248** in both cells. **COUNT DISAGREEMENT #1** (§8.5) | **F10-6** |
| L6 | `[BP147]` witness docstrings: "(TIER: **EVIDENCE**)" ×3 (`:388`, `:394`, `:400`) | these are `decide`-closed numeral facts **inside** the kernel (`bp143_Q (fun _ => true) 4 = -4`), and all three are in the module's `[]` set; the tier is `[K0]` | tier is **`[K0]`**; "EVIDENCE" there is a docstring typo and must not demote the witnesses — **the exact round-32 `[BP146]` defect repeating** (delta 5 §1 L5) | **F10-6** |

**R1 — a liveness control must change the object being counted, not merely relabel it.** Adopted because L3 is, by the round-33 record's own count, the **second** round in a row in which a Lead anti-fitting control was itself unfit — and because the *general* lesson is checkable on
the bytes in front of me: reverse-`turn` provably leaves the counted multiset invariant. Operationally, a control that provably leaves the measured multiset invariant is **negative evidence about
the control**; it must be printed as a dead control and scored as a `NEG` self-test case, never as a liveness claim.

**R2 — `def … : Prop := True` as a scope marker is forbidden; a bare obligation must carry its real statement.** Adopted because `[CI97]`:208 and `:212` are tautologies dressed as open
obligations. They are harmless in themselves (`True` cannot be mistaken for a theorem, and neither is asserted), but any future gate that counts bare `def:Prop` as *obligations* would
over-count by two **fake** ones — the mirror image of the `[A298]`/`[A300]` false-positive class that bit `[GATE33]`'s `DEF_PROP` check. Compare `s106_open`, `r142_asymptotic_open`,
`r143_asymptotic_open` (`:242`), `r139_unicyclic_revisit_le_one_open`, which all carry real statements. Scope notes belong in prose or in a `## What this does NOT license` section.

**Also corrected in `[D5]` this round, and not to be re-quoted from it:** `[D5]`'s Σ is a **round-32** Σ (2,952/150/37/18/6/144). It is correct for its own module set and **wrong for
round 33's** (2,901/185/41/0/7). The two are not comparable and neither may be substituted for the other (§8.4).

---

## 7. UNVERIFIED

### U1 — `a296_cutFreeCountingObligation` (`C < 2`) is **open**, and its uniform-transport instance is **false**

`scratch-codex/persist-a-width/A296CutFreeSurvivorType.lean:247` declares `∃ a b, b > 0 ∧ a < 2·b ∧ ∀ n L, |cutFree n L|·b^L ≤ a^L`, with the honest comment that for the uniform
transport the measured density is `43/64`, so the rate is **exactly 2** and a `C < 2` law needs a *different, richer* word→block map. `[A302]`:488 restates it as
`a302_C_lt_2_not_licensed` and refuses to assert it; `[A303]`:55 says the same. **No lane may quote `43/64` as progress toward `C < 2`** — it is progress toward an exact rate of 2.

### U2 — families **16, 17, 18, 19** are all unproved

* **16** — `64/64` class closures claimed, but **three assembly `def : Prop`s open**; a class count is not a family theorem.
* **17** — `12 of 72` fine + `12 of 12` coarse classes, with **`cap86` still BFS-derived `[E]`**, and the assembly obligations open.
* **18** — a **prefix** only: parameters, potentials, twelve band-1 class lemmas; `caseI95_step_open` is **false as literally stated** (delta 5 §3(a)), and `[CI97]`:124 now makes the
  obstruction a kernel theorem.
* **19** — a **prefix** only (`[CI96]`, round 32): twelve class lemmas, three bare obligations (`caseI96_step_open`, `_no_drift_open`, `_q9_full_linear_excess_open`), all **open**.
* `FAM18_TMIN = 5` and `FAM19_TMIN` are **extrapolations** from the full table; every published clause is band-1 only. Round 34's P7 lane is commissioned to build the q = 9 clause table,
  which is the first step that could make `FAM19_TMIN` evidence rather than extrapolation — it will still not be a family proof.

### U3 — `r139_unicyclic_revisit_le_one_open` is still bare

`scratch-codex/persist-c/Round139RankOneRungNine.lean:757`: `∀ s N, rUsedUpTo s N = 1 → revisitCount s N ≤ 1`, never asserted. The `N = 9` cell of the rank-1 corridor **is** empty
(`:698`) and the hypothesis is **inhabited** at `N = 9` (`tbBoard`, the `Round92.twoBlack` abbreviation, `:765`), so emptiness is not vacuous — but the **global** obligation, and the header's prose "no corridor inhabitant
up to `N = 32`", are both unverified this round. If the `Prop` is true the corridor is empty for all `N`; if false the sharp bound is the first inhabited `N ≥ 10`.

### U4 — the `2^24` enumeration is still exponential

The round-32 parity law (`[S108]`/`[S110]`) removes **one factor** (all odd `P`, half of even `P`); it removes no exponent. `S87.survivorComplete 24 12`, `s93_no_consistent_word_24` and
`¬ ConsistentWord 24 w` remain open, and no round-33 lane touched the meet-in-the-middle representation problem. **`2^24` full enumeration is still infeasible and still not attempted.**

### U5 — Daytona: shut down, and round 33 added **zero** new data

`research/daytona-2026-12-08/DAYTONA_SHUTDOWN_DONE.txt` = `2026-12-08T15:45:46Z` (21 bytes, the file's entire content); campaign close is corroborated from inside the archive
(`sweep_results.log` ends `15:43:11 UTC`, 155 s before the stamp). **Measured this wake:** the newest file in `research/daytona-2026-12-08/` is `SUMMARY.md` at **`2026-12-09 23:01`**, and no
file in the directory has an mtime inside round 32 or round 33 — so the "ninth round with zero new data" is **verified by mtime**, not asserted. The archive's eight `DIFFER` entries
(`DAYTONA_CROSSCHECK_2026-12-09.md`) still govern how its prose figures may be quoted: never cite an archive mtime as a job timestamp.

### U6 — unchanged from delta 5 §5.4 (so the register stays complete)

`S87.survivorComplete 24 12`; `s93_no_consistent_word_24`; `¬ ConsistentWord 24 w`; the `2^24` enumeration; the meet-in-the-middle feasible set; `C < 2` for a richer map;
`rUsedUpTo ≤ 3` in general form (**false**); the rank-1 corridor; family 17's assembly obligations with `cap86` `[E]`; and **every** family-18/19 obligation. **Families 18 and 19 are not
proved. No row in this document licenses "family 18", "family 19", "a family-18/19 class" or "the eighteenth/nineteenth family".** Both source files repeat `族 1x 未证明，禁止计入族账`.

---

## 8. Σ digest appendix (recomputed, with 实测 / 转述 labels on every cell)

### 8.1 Method — the exact commands, so any cell can be re-derived

```
lines    : wc -l <module>
bytes    : stat -c%s <module>
md5      : md5sum <module>
thm      : grep -cE '^(private |protected )?(theorem|lemma) ' <module>
prints   : grep -c '^#print axioms' <module>
def:Prop : grep -cE '^\s*(noncomputable )?def +[A-Za-z0-9_]+.*: *Prop' <module>     # arity-aware
def:Prop : grep -cE '^\s*(noncomputable )?def +[A-Za-z0-9_]+ *: *Prop' <module>      # nullary only
[]       : grep -c 'does not depend on any axioms'                  <log>
choice   : grep -c 'Classical.choice'                               <log>
rows     : grep -cE "^'[^']+' (does not depend on any axioms|depends on axioms:)" <log>
pext/quot: grep -c '\[propext\]' / grep -c '\[propext, Quot.sound\]' <log>
```

Logs are the seven files in `research/gate-logs-2026-12-10-round33/`. Every cell in 8.2 is **实测** (this lane, this wake). Nothing in 8.2 is copied from the round-33 record, from `[D5]`, or
from a lane `.summary`.

### 8.2 Per-module digest — **all cells 实测**

| module | lines | bytes | md5 | thm | prints | `def:Prop` all | bare | `[]` | `pext` | `quot` | `choice` | rows |
| :--- | -: | -: | :--- | -: | -: | -: | -: | -: | -: | -: | -: | -: |
| `[S110]` | 446 | 19,807 | `b1d76523172a` | 43 | 43 | 1 | 0 | 9 | 18 | 16 | 0 | 43 |
| `[S111]` | 267 | 12,546 | `acc15488685d` | 14 | 14 | 0 | 0 | 7 | 0 | 7 | 0 | 14 |
| `[A302]` | 533 | 24,544 | `3aaeeba697da` | 36 | 36 | 2 | 1 | 6 | 11 | 19 | 0 | 36 |
| `[A303]` | 676 | 30,832 | `98a6f6692ff3` | 41 | 41 | 0 | 0 | 3 | 10 | 28 | 0 | 41 |
| `[BP147]` | 433 | 19,409 | `51809aed4305` | 23 | 23 | 0 | 0 | 3 | 2 | 18 | 0 | 23 |
| `[R143]` | 315 | 13,812 | `4b552b20d2f1` | 15 | 15 | 2 | 2 | 10 | 0 | 5 | 0 | 15 |
| `[CI97]` | 231 | 9,688 | `fb24175f72a7` | 13 | 13 | 2 | 2 | 3 | 0 | 10 | 0 | 13 |
| **Σ** | **2,901** | **130,638** | — | **185** | **185** | **7** | **5** | **41** | **41** | **103** | **0** | **185** |

**Internal cross-checks, all passing:** `rows = [] + pext + quot` in every row (`43 = 9+18+16`, `14 = 7+0+7`, `36 = 6+11+19`, `41 = 3+10+28`, `23 = 3+2+18`, `15 = 10+0+5`, `13 = 3+0+10`);
Σ column-wise totals agree with the column sums (`41 + 41 + 103 = 185`); `thm = prints` everywhere (no `def`-printing module this round). **`choice = 0` in all seven modules** — verified
both by `grep -c 'Classical.choice'` (0 in every log) and by the partition table closing exactly.

**Zero-axiom rows, named (实测 from the logs):** `[S110]` 9 = `s110_right4_eq_id`, `s110_iter_mul4`, `s110_eval_{24,26,28,30}_mod4`, `s110_eval_zero_{candidateGeom,driftConj}_false`,
`s110_truth_zero_24` · `[S111]` 7 = `s111_shift_compose`, `s111_orbit_closed_8points`, `s111_diagonal_period_not_{1,2}`, `s111_diagonal_witness`, `s111_shift_not_free`,
`s111_dirOf_evals` · `[A302]` 6 = `a302_toList_length`, `a302_toBlock_eq`, `a302_k4_satisfied_L7_witness`, `a302_k4_{matched,omitted}_L8`, `a302_ratio_at_break` · `[A303]` 3 =
`a303_toList_length`, `a303_toBlock_eq`, `a303_transient_ratio_L7_L8` · `[BP147]` 3 = the three witnesses · `[R143]` 10 = `r143_blank_threshold_{six,seven}`, `r143_step_by_one_witness`, `r143_step_zero_witness`, `r143_blank_step_not_two`, and
`r143_blank_witness_{four,five,six,seven,eight}` · `[CI97]` 3 = `a97_spec`, `b97_spec`, `ci97_band1_inhabited`.

**Note on the `def:Prop` split.** The **arity-aware** count is 7: `s110_driftPhase` (`:138`, a *definitional predicate*, used and proved equivalent to `s100_driftConj` at `:149`),
`a302_MatchAtUniform` (`:309`, parameterised predicate), `a302_C_lt_2_not_licensed` (`:488`, bare), `r143_blank_linear_lower_open` (`:227`), `r143_asymptotic_open` (`:242`), and `[CI97]`'s two
(`:208`, `:212`). The **nullary** count is 5 — and of those five, **two carry no statement at all** (`:= True`), so only **three** carry any statement, one of which (`:488`) is an explicit
disclaimer rather than an obligation, leaving **two** genuine bare obligations (`:227`, `:242`).

### 8.3 Cells that are **转述**, not 实测 — kept separate on purpose

| cell | source | why not re-measured |
| :--- | :--- | :--- |
| `[GATE33]` `SELFTEST_PASS=67/67`, `MISSING_LOG=7` | round-33 record | running the tool is out of this lane's scope |
| `[F9C33]` `SELFTEST_PASS=66/66`, `3,051,136`, `721,808` | `[F9-33]`:47–`:229` | **no census script executed** by this lane |
| `L = 15, 16 → 22016, 44032` | `[F9-33]`:55 | `[E]`; I checked only `172·2^(L−8)` arithmetic |
| zero-drift word counts `36` (`P=8`), `400` (`P=12`) | Lead's `#eval` | not in any module |
| `1,764` violations of the weak Lipschitz form | round-33 record | I checked only the three cited `(t,L)=(4,31..33)` cases by hand |
| Daytona figures and `SUMMARY.md` mtime class | `research/daytona-2026-12-08/` | I read the directory listing and `SUMMARY.md`'s header only |

### 8.4 The five Σ numbers, and the ones they replace

**Round 33: 2,901 lines · 185 theorems · 41 zero-axiom rows · 0 `Classical.choice` · 7 arity-aware `def:Prop` (5 nullary, 2 of them `:= True`).** Round 32 (`[D5]`:37, `:444`): 2,952 ·
144 · 37 · 18 · 6. **The two Σs are over different module sets and must never be mixed**: round 32's 18 choice rows are `[CI96]`'s `omega`-over-`Int`, and round 33 has no such module. The
record's round-33 closeout states `185 theorems / 41 axiom-free / 2,901 Lean lines`; my recount **agrees on all three**, and adds the two cells the record did not state module-by-module
(`def:Prop = 7/5` and `choice = 0`).

### 8.5 COUNT DISAGREEMENTs — **one**, plus two record-versus-bytes notes

* **#1 — `[A302]`'s `def:Prop` label.** Round-33's acceptance table gives `A302` as `2 (bare)`. Measured: **2 arity-aware, 1 bare** — the second declaration is the *parameterised*
  `def a302_MatchAtUniform (k : Nat) (p : Row) : Prop` (`:309`), a predicate with a `Decidable` instance used as a hypothesis, exactly the `a298_MatchAtUniform` / `a300_MatchAtUniform` class
  delta 5 §1 L2 and §6.2 #2 ruled on. **Both sides listed; this file reports 2 / 1** and names both, and Σ therefore uses `7 / 5`. Same class as round 32's A300 row: a label whose *intent*
  was "bare obligation" and whose *pattern* also catches predicate definitions — and the pattern stays authoritative, because a Σ that changes its pattern between rounds is not a Σ.
* **Note A (md5, not a count) — `[GATE33DOC]`.** Record: `research/GATE_TOOL_ROUND33.md` md5 `eaa0ad1e321161c6a694ac5114a3060b`. Measured this wake: `eed18b333ab9af2bb9d19a9f1ce1b3b3`,
  **1,123 lines both sides**. Either the document was edited after the record's md5 was taken (`mtime 11:58:43`, the same minute the `[GATE33]` fix landed at `11:58:01`) or the record's
  digest is stale. I did not "correct" the file and did not adopt either value as canonical; the `[GATE33]` md5 itself **does** match (`358a335f98ff…`, 2,188 lines).
* **Note B (unresolved, external) — `[F9C33]`'s double-run digest.** The round-33 record reports the two `--all --quiet` runs byte-identical at `3ec8be6185150bcc4c7303bd23f34506`; `[F9-33]`
  reports its own two runs identical at `c8280f6389544d3010898477e77e83da`. Both claim determinism; the digests differ, so they are runs of different script bytes or different flags. **I did
  not execute either**, so I record the divergence and claim nothing about it. It affects no mathematical cell.

---

## 9. One licensed sentence

The following is the **only** sentence in this document offered as an externally quotable conclusion. Everything in §2 is conditional on its stated hypotheses and on the reader accepting the
kernel; nothing in §7 is included.

> Round 33 turns three measurements into kernel statements — under the fixed uniform transport the width-5 cut-free census satisfies `|cutFree 5 7| = 96` together with `172 ≠ 2 · 96` and
> `|cutFree 5 (L+1)| = 2 · |cutFree 5 L|` for every `L ≥ 8`, so the density is exactly `43/64` from level 8 on, the doubling break sits at `7 → 8`, and the census is pinched to
> `2^(L−1) ≤ |cutFree 5 L| ≤ 3 · 2^(L−2)`; a family-19 band-1 level has no band-1 successor for any `t ≥ 4`, level or direction; and `blank`'s rank-used horizons at ranks 6 and 7 are two-point
> theorems at `28` and `30` — and adds two structural facts of the same kind: the geometric candidate filter's popcount parity is necessary for every `P` and sufficient at `P ≡ 2 (mod 4)`,
> where the drift conjunct holds automatically for every word, and the retired port quantity `Q = N − 2·popcount` admits no additive constant bound while its extremal, zero and fiber structure
> is exactly popcount's — none of which proves any family of Case I, closes any front, or advances the `C < 2` counting obligation.

Every clause is one of the ten rows above; none of it is `[E]`; it makes **no** priority claim of any kind; and it asserts **no** closure of any front, family, obligation or `def : Prop`. In particular it does **not** say that families 18/19 are proved (§7 U2), that `43/64` can be improved or that `C < 2` is nearer (§7 U1), that any bare `Prop` is decided
(§8.2), or that the band-1 theorem is a completeness result for the coloured successor table (§5.2).
