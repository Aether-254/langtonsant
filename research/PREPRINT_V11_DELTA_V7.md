# Preprint v11 — Appendix R, delta 7: round 34 absorbed

**Lane:** F10, round 34/35 boundary (paper / delta). **Owned file:** this one, created. **No other file touched, renamed, edited, compiled or run** — no `.lean` written, no `lake build`, no `SingleBlackEarly`/`SingleBlackFull`, no gate tool and no census script executed. **Snapshot:** `2026-12-10 13:58 +08:00`, `release/v0.1-2026-12-08`. **The disk was still moving while this was written** (round-35 lanes were landing); anything whose mtime is after the snapshot is out of scope and is named as such, never absorbed (§7 U6).
**Predecessor:** `research/PREPRINT_V11_DELTA_V6.md` (595 lines, 59,660 B, md5 `f5c9e4a524b37a382e823817ecaa7eb4` — **re-measured this wake**). Its §0–§9 skeleton, scope tags, `LICENSES`/`DOES-NOT-LICENSE` pairing, citation-key style and Σ discipline are carried forward in *shape*; every number below is **recomputed from bytes this wake**, none copied from `research/CAMPAIGN_STATE.md`. **That file changed under this delta**, so it is recorded as a measured pair, per R3: at first read it was **6,849 lines, md5 `49e1d8eabd87ca5859ca0407ba14899d`** (round-34 block `:6613`–`:6848`); at `13:55` the Lead appended a round-35 block and it became **6,919 lines, md5 `f09d16e930520f0c467ed15ac20969bf`**. Every round-34 line number cited below was **re-resolved after the append** and still lands on the same text (`:6490`, `:6664`, `:6678`, `:6705`, `:6744`, `:6821`, `:6832`, `:6841` spot-checked), because an append cannot renumber (§8.5 Note C).

**What this is.** Ten round-34 rows — **seven gated `.lean` modules**, **two tools**, **one paper artifact** — each with a quartet: what it **proves in the kernel**, what it **licenses**, what it **does not license**, and its **axiom profile**. Round 34 is the round in which the width-5 cut-free census stopped being a table: `|cutFree 5 L|` is now a **closed form at every `L ≥ 4`** (`43·2^(L−6)` for `L ≥ 8`, `3·2^L/4` for `4 ≤ L ≤ 7`, both kernel, both universal), with the **mechanism** proved as well — cut-freeness below 5 is a **decision on the first 8 bits**, so the count is a cylinder count — and in which the first open `def : Prop` of the campaign was closed in **each** direction: one discharged true, one refuted.

**What it is not.** Not a release. **No front is closed. No `def : Prop` of round 34 is proved. No family of Case I is proved** — families 16, 17, 18, 19 stay unproved and family 20 does not exist yet as anything but a round-35 dispatch row (§7). `A306` — the kernel refutation of `a296_cutFreeCountingObligation` — was **named by round 34 and has not landed**; its mathematics is a **Lead derivation**, not a theorem (§7 U1). `FAM19_TMIN` stays an extrapolation. **Verbs used for this document:** `wc`, `stat`, `md5sum`, `grep`, `sed`, `ls`, `find`, `date -r`, and hand arithmetic.

---

## 0. Reading guide

### 0.1 Scope tags (unchanged since delta 1 §0.1)

`[K]` kernel theorem · `[K0]` kernel, axiom-free · `[KD]` kernel whose content is a finite `decide` · `[O]` open `def … : Prop` · `[E]` external computation, outside the kernel · `[?]` self-reported with no archived log · `[N]` no artifact. **`def : Prop` is never a theorem**, counted by the arity-aware pattern `^\s*(noncomputable )?def +\w+.*: *Prop` (delta 2 §0.1), with the nullary-only count printed beside it and the fake (`:= True`) count printed beside *that*.

Round 34 has **seven** arity-aware `def : Prop`, **five** of them nullary, **zero** of them fake — and the five bare ones split **three ways**, which is the round's convention lesson (§8.2): two are `…_C_lt_2_not_licensed` **disclaimers** (`[A304b]`:907, `[A305]`:780), one is the **knowingly-false over-generalisation** `a305_all_L_equality_not_licensed` (`[A305]`:787, refuted twenty lines earlier at `:736`), and only **two** are genuine open obligations (`[R144]`:366, `:376`). `private` declarations: **0** in all seven modules; `def … : Prop := True`: **0** (verified twice — by the `:= True` pattern and by a file-wide `grep -E ':= *True'`, which returns nothing in all seven).

### 0.2 Citation key and the Σ spine (recomputed this wake, not copied)

| key | module (`scratch-codex/…`) | md5 (12) | lines | bytes | thm | prints | `def:Prop` all / bare / fake | `[]` | `choice` |
| :--- | :--- | :--- | ---: | ---: | ---: | :-: | :-: | :-: | :-: |
| `[A304]` | `persist-a-width/A304CutFreeClosedFormEight` | `a3c91201954d` | 441 | 20,438 | 25 | 25 | 0 / 0 / 0 | 2 | 0 |
| `[A304b]` | `persist-a-width/A304bCutFreeTransferMatrix` | `a76ac017ae8d` | 979 | 42,541 | 63 | 63 | 2 / 1 / 0 | 5 | 0 |
| `[A305]` | `persist-a-width/A305CutFreeEqualityRegion` | `f95bfbb41799` | 843 | 37,808 | 47 | 47 | 3 / 2 / 0 | 3 | 0 |
| `[S112]` | `persist-b/S112CandidateGeomResidueZeroCriterion` | `ba1bd81e9a99` | 249 | 11,192 | 14 | 14 | 0 / 0 / 0 | 6 | 0 |
| `[BP148]` | `persist-bprime/BP148PortVoltageFiberCardinality` | `0d23e8967383` | 488 | 21,002 | 27 | 27 | 0 / 0 / 0 | 6 | 0 |
| `[R144]` | `persist-c/Round144RankUsedLadderSixSevenEight` | `48f32e6019fc` | 497 | 22,424 | 31 | 31 | 2 / 2 / 0 | 26 | 0 |
| `[CI98]` | `persist-d/CaseI98Family19ClauseTable` | `4b604cbc940c` | 355 | 17,312 | 26 | 26 | 0 / 0 / 0 | 18 | 0 |
| **Σ** | — | — | **3,852** | **172,717** | **233** | **233** | **7 / 5 / 0** | **66** | **0** |

**Every cell in this table is 实测 (measured this wake by this lane)**, per §8.1's exact commands, from the modules themselves and the seven logs in `research/gate-logs-2026-12-10-round34/`. `thm = prints` in all seven rows, so every `#print axioms` line names a `theorem` — no `[A300]`-style theorems-versus-defs gap this round either. The Σ is **3,852 lines / 233 theorems / 66 zero-axiom rows / 0 `Classical.choice` / 7 arity-aware `def:Prop` (5 nullary, 0 fake)** and every one of those five numbers reproduces the round-34 closeout (§8.4) — with **one** exception that is a Σ over a partial row set and is therefore booked as **COUNT DISAGREEMENT #1** (§8.5): the closeout prints `Σ 2,807+ lines`, which is the sum of the **four** rows whose line counts that table happened to carry, not of the seven.

### 0.3 The archive: round 34 **has** a gate-log directory, created before dispatch, and it is complete

`research/gate-logs-2026-12-10-round34/` holds exactly the **seven** `.lean.log` files named by its own `README.md` (`951202009d66197f1081faa1c5cb38ad`, 24 lines, mtime `12:53`; the file itself says it was created at `12:50`, and the seven lane logs are `13:00`–`13:22`, so the archive predates every artifact it holds), plus their seven `.summary` files. There is **no `round32`** directory (delta 5 §0.3's defect, still unfixed by design) and **no gap in round 34**: `ls` returns seven logs and every one is non-empty. All **49 axiom-family cells** in §8.2 (`[]` / `propext` / `Quot.sound` / `choice` × 7 modules) come from those durable logs, not from `/tmp`.

`research/gate-logs-2026-12-10-round35/` exists too (`README.md`, `bc1e71dfc25800e729ab5518df2900e5`, 22 lines, mtime `13:50`), naming **seven** round-35 modules; at snapshot **two** exist — `S113LayerTableMinimalPeriodSelfContained.lean` (195 ls, 9,570 B, md5 `25adef0a1839b1ddda944f88861c56f9`, 13:53) and `Round145RankUsedStrictIncrease.lean` (401 ls, 18,971 B, md5 `5b4235c8e203e5e7466a7b0dc3fe6709`, 13:57) — and `A306`, `A307`, `CaseI99`, `BP149`, `CaseI100` do **not**. **No round-35 row enters this delta**: the S113 pair (`.lean.log` 1,036 B 13:54, `.summary` 2,455 B 13:54, `…lead-recompile.log` 555 B 13:55) and the record's `7/7` acceptance are named in §7 U6 and counted nowhere in §8.

### 0.4 The two tools and the one paper artifact

| key | path | md5 (12) | lines | bytes | mtime | tier |
| :--- | :--- | :--- | ---: | ---: | :--- | :--- |
| `[GATE34]` | `scripts/gate_round34.py` | `41d6c1c2a5bc` | 2,865 | 128,755 | 12:57 | tool |
| `[GATE34DOC]` | `research/GATE_TOOL_ROUND34.md` | `d4086e99d110` | 779 | 63,200 | 12:58 | tool report |
| `[F9C34]` | `scripts/fam_census_round34.py` | `c4a84b3bd6d3` | 1,660 | 73,960 | 13:00 | `[E]` |
| `[F9-34]` | `research/F9_ROUND34.md` | `6afafb4e0517` | 430 | 22,245 | 13:02 | `[E]` |
| `[D6]` | `research/PREPRINT_V11_DELTA_V6.md` | `f5c9e4a524b3` | 595 | 59,660 | — | paper |
| ref | `scripts/gate_round33.py` | `358a335f98ff` | 2,188 | 96,655 | 11:58 | **byte-identical**, unchanged |

`[GATE34]`'s three new capabilities are on the bytes, not just in the prose: `FAKE_OBLIGATION` exists as a printed verdict token (`scripts/gate_round34.py`:1306) and is wired into the self-test (`:1856`, `:2076`); `--ledger-remeasure` exists as a flag and a verdict (`:1104`–`:1209`, `LEDGER_VERDICT` at `:1209`); and the `DEF_PROP all=/bare=/fake=` convention is **printed with its definition** at `:25`–`:27`, where `bare` is defined as *nullary **and not fake***. That definition is why `[A304b]`'s parameterised `a304b_MatchAtUniform` (`:279`) is not a "bare obligation" — the same convention ruling that round 33 got wrong for `[A302]` and that round 34's own `[GATE34]` now encodes (§6 E4).

`[GATE34DOC]`'s md5 `d4086e99…` **matches** the round-34 record's cell (`d4086e99d110`), unlike round 33's, which did not. That is the one record-versus-bytes defect of round 33 that round 34 did **not** repeat (§8.5 Note A).

---

## 1. What round 34 is

Ten lanes, **one closed form per front**, all `pi` DeepSeek (`aeon/deepseek-v4-pro` ×7 and `aeon/deepseek-flash` ×3), **zero Codex**, **zero `antigravity` subagents**, on disjoint owned filenames with one `.summary` each, all gated by the Lead on **bytes**. The gate is the six-part one: `EXIT=0`, `printed == total`, `sorryAx`-in-log `= 0`, `ofReduceBool` `= 0`, `trustCompiler` `= 0`, no custom `axiom`/`private theorem`/`native_decide` — **plus** an inhabited witness.

**Result: 10/10 PASS**, Σ **233 theorems / 66 axiom-free / 3,852 Lean lines / 0 `Classical.choice`**, every md5 byte-stable across the Lead's own compiles, and **`Classical.choice` = 0 in all seven modules** — the round-32 `[CI96]` pattern does not recur even though two of the seven modules (`[R144]`, `[CI98]`) are `Int`/`omega`-heavy.

**The shape of the round, in one line:** Front A got a closed form **and** a mechanism **and** a sharp boundary (`[A304]`, `[A305]`, `[A304b]`), Front B got its residue-0 criterion **and** a 0-axiom refutation of the natural sufficiency guess (`[S112]`), Front C got a **universal** monotonicity theorem where a census was ordered (`[R144]`), Front D got an honest fallback that **agrees with a disjoint Python census** that the family-19 table does not exist (`[CI98]` vs `[F9C34]`), Front B′ got a **binomial** fiber law and stayed **retired** (`[BP148]`), and the audit layer learned to **refuse a fake obligation** and to **re-measure its own ledger** (`[GATE34]`).

---

## 2. The round-34 delta: ten rows, ten quartets

Rows L1–L7 are the seven gated modules, L8–L9 the tools, L10 the paper artifact. **Each row carries exactly one LICENSES / DOES-NOT-LICENSE pair**, and every claim in either half ends in a `file:line` citation that this lane re-`grep`-ed against the statement it names (§2.1 lists them all in one place so a reader can spot-check the pair directly).

### L1 `[A304]` — `A304CutFreeClosedFormEight` (441 ls · `a3c91201954d`)

**PROVED (kernel).** `a304_doubling` (`:317`): `∀ L ≥ 8, |cutFree 5 (L+1)| = 2·|cutFree 5 L|`, by an explicit **two-sided append/pop bijection** (`a304_extend` `:121`, `a304_pop` `:125`, `a304_pop_extend` `:129`, `a304_extend_pop` `:139`, `a304_extend_injective` `:147`, `a304_extend_surjective` `:156`), landed on the cut-free subset through append-invariance `a304_cutFreeBelowDec_push` (`:229`); the exact `List` identity `a304_cutFreeList_succ_eq` (`:287`) is then pure `length_append`/`length_map`. `a304_cutFree_count_general` (`:328`): `= 172·2^(L−8)`; `a304_cutFree_count_closed` (`:346`): `= 43·2^(L−6)`. The only `decide` leaves are the base-8 census (`a304_sanity_L8_decide`, `:367`, 256 words) and single-word witnesses.

**LICENSES** — for the **uniform transport at `n = 5`**: the count is a closed form for **every** `L ≥ 8`, with ratio **exactly 2**, equivalently density **exactly `43/64`**; and the extension being a bijection (not a bound) matters, because it makes "exactly two cut-free extensions of every cut-free word" a kernel statement rather than an averaged one.

**DOES NOT LICENSE** — **`n ≠ 5`**, which the file says itself (`:433`–`:434`): the census `a296_cutFreeList n L` has no closed form for any other `n`, and all **93** `cutFreeList` occurrences in the module are `cutFreeList 5`. Nor the step `7 → 8` (`:429`–`:431` restates `172 ≠ 2·96` as a *boundary*, not a case of the law). Nor any `C < 2` law for **this** transport (`:421`–`:424`), nor for any richer one. Nor an ant-trajectory, highway or density-of-states statement (`:425`): every statement is closed-block combinatorics over `a296_toBlock`. Nor is `a304_consistency_table` (`:374`) an independent corroboration — its own docstring and its proof (`:376`–`:381`) build the `L = 8..12` row **from `a304_cutFree_count_closed`**, so it is a self-consistency check of the theorem, not a measurement of the census (§5.4).

**AXIOM PROFILE** — `[]` **2** (`a304_toList_length`, `a304_toBlock_eq`) · `[propext]` **7** · `[propext, Quot.sound]` **16** · `choice` **0** · custom axiom **0** · `sorryAx` **0**.

### L2 `[A304b]` — `A304bCutFreeTransferMatrix` (979 ls · `a76ac017ae8d`)

**PROVED (kernel).** The **mechanism**: `a304b_run_eq_take8` (`:267`) — the automaton's state after reading `w` **is** `w.toList.take 8` — via `a304b_foldl_step_eq_take` (`:261`); `a304b_automaton_eq_cutFree` (`:698`) — acceptance equals `a296_cutFreeBelowDec 5`; `a304b_match2_eq_prefixMatched` (`:544`) and `a304b_match4_eq_prefixMatched` (`:570`) — the two live checks are exactly `prefixMatched 2` / `4`, with their local forms `a304b_matchAt_uniform_two_iff` (`:365`, `b0≠b2 ∧ b1≠b3`) and `a304b_matchAt_uniform_four_iff` (`:390`, `cnt[b0,b2,b4,b6]=2 ∧ cnt[b1,b3,b5,b7]=2`); odd `k` impossible (`a304b_matchAt_uniform_odd_impossible`, `:340`). Then `a304b_cutFreeBelowDec_push` (`:725`), `a304b_countP_double_cutFree` (`:736`), `a304b_transfer_doubling` (`:760`), `a304b_count_from_eight` (`:815`), the two **breaks** (`a304b_break_at_three`, `:836`, `12 < 2·8`; `a304b_break_at_seven`, `:843`, `172 < 2·96`), the identity `96 = 2·48` (`a304b_doubling_holds_six_to_seven`, `:830`), and the layer counts `a304b_live_state_counts` (`:850`) / `a304b_total_live_states` (`:862`).

**LICENSES** — the census is a **prefix (cylinder) condition on the first 8 bits**, anchored at the word start; hence for `L ≥ 8` the count is `172·2^(L−8)` by counting, not by induction; hence `43/64 = 172/256` is a density of **8-bit cylinders**; hence the `3/4` region is the regime in which the width-4 check is not yet live (the odd half has `< 4` bits when `L ≤ 7`). The window length is **proved constant in `L`**, which is the strongest form of locality available here.

**DOES NOT LICENSE** — **any two-sided subshift claim**: the file states it (`:899`–`:901`) and so does its summary — `172` and `367` count **anchored prefixes**, i.e. nodes of a prefix trie, not states of a bi-infinite SFT. Nor "SFT" in the strict two-sided sense, nor a **minimality** claim for `w = 8`: the window is proved **sufficient**, and the sharpness ("7 bits do not suffice") is currently a **Lead enumeration** (`research/gate-logs-2026-12-10-round35/LEAD_INDEPENDENT_CHECK.md`:§2, `[E]`, 40 disagreeing pairs at `L = 8`), not a kernel theorem — `A307` is the round-35 module commissioned to prove it (§7 U7). Nor a negative `¬ ∃ w` statement (`:896`–`:898` says none is asserted or needed). Nor `C < 2` for this transport (`:891`–`:893`), nor any trajectory claim. And `367` is the **sum of the layer sizes**, `1+2+4+8+12+24+48+96+172`, not a count of distinct 8-bit residues.

**AXIOM PROFILE** — `[]` **5** (`a304b_toList_length`, `a304b_toBlock_eq`, `a304b_cnt_pair_eq_one`, `a304b_bnot_eq_true`, `a304b_run_inhabited`) · `[propext]` **28** · `[propext, Quot.sound]` **30** · `choice` **0** · custom axiom **0** · `sorryAx` **0**.

### L3 `[A305]` — `A305CutFreeEqualityRegion` (843 ls · `f95bfbb41799`)

**PROVED (kernel).** `a305_cutFree_length_L_le7` (`:561`): for `4 ≤ L ≤ 7`, `|cutFree 5 L| = 2^L − 2^(L−2)` — **stronger** than the commissioned equality, since it names the count, not only the ratio; `a305_equality_region` (`:569`): `4·|cutFree 5 L| = 3·2^L` on that region. The three components: the odd-half length is exactly `L/2` (`a305_evOd_lengths` `:133`, `a305_row_od_length` `:169`), the `k = 4` check **cannot** fire for `L ≤ 7` (`a305_prefixMatchedDec_four_false_of_le_seven`, `:421`) and odd widths die (`a305_prefixMatchedDec_odd_false`, `:407`), so the decision collapses to `k = 2` (`a305_cutFreeBelow_five_eq_not_k2`, `:442`); and the `k = 2` exclusion removes exactly `2^(L−2)` words (`a305_k2_fraction`, `:250`) — by a **base `L = 4` over 16 words plus a doubling induction**, not a 128-word `decide` at `L = 7`. The **sharp boundary**: `a305_cutFree_count_from_eight` (`:697`, re-derived), `a305_three_quarters_strict_from_eight` (`:721`, `4·|·| < 3·2^L` for `L ≥ 8`) and `a305_not_equality_from_eight` (`:736`).

**LICENSES** — the `3/4` region is a **proved region with a proved edge**, and the edge coincides with `[A304]`'s: both turn on "the `k = 4` check goes live exactly when both parity halves reach length 4", i.e. at `L = 8`. Also that the deviation at `L = 8` is **strict and quantified**: `688 < 768` in units of `2^(L−8)`.

**DOES NOT LICENSE** — no `∀ L` equality (`a305_all_L_equality_not_licensed`, `:787`, is that false claim parked at 0 cost **and refuted** at `:736`); nothing about `n ≠ 5` (again `cutFreeList 5` only); no `C < 2` (`:780`); no trajectory statement; no "`L ≤ 7` is the only even-`L` regime" or any even-`L` law; and the two bare `Prop`s are **not** theorems (they are never asserted — four textual occurrences each, all in prose or in their own `def`).

**AXIOM PROFILE** — `[]` **3** (`a305_cnt_pair_eq_one`, `a305_toBlock_eq`, `a305_toList_length`) · `[propext]` **8** · `[propext, Quot.sound]` **36** · `choice` **0** · custom axiom **0** · `sorryAx` **0**.

### L4 `[S112]` — `S112CandidateGeomResidueZeroCriterion` (249 ls · `ba1bd81e9a99`)

**PROVED (kernel).** `s112_candidateGeom_iff` (`:154`): at `P % 4 = 0`, `candidateGeom P w = true ↔ countTrue w P % 2 = 0 ∧ wordDrift P w ≠ (0,0)`, with the `Bool`-level equality `s112_candidateGeom_eq_criterion` (`:147`) and the coordinate form `s112_criterion_iff` (`:161`) resting on `s112_drift_nonzero_component` (`:128`, **0 axioms**). The heading half is `s112_heading_iff_even` (`:105`). The **negative**: `s112_even_not_sufficient` (`:219`) — `¬ ∀ P w, P%4=0 → even → candidateGeom = true` — **at 0 axioms**, witness `(24, fun _ => false)`; separated on both sides by `s112_even_candidateGeom_witness` (`:194`, `(24, maskWord 0x2842)`, true) and `s112_even_not_candidateGeom_witness` (`:205`, `(24, all-false)`, false).

**LICENSES** — with `[S110]`'s residue-2 theorem, Front B's filter is **characterised on both live residues**: parity is forced by `P % 4`, the drift conjunct is **automatic** at residue 2 (all `w`, `[S110]`:226) and a **live constraint** at residue 0; and "even popcount suffices" is **false** at residue 0, non-vacuously, at `P = 24`.

**DOES NOT LICENSE** — sufficiency at residue 0 (that *is* the theorem's negation); **which** even words have zero drift (the separating family, not a characterisation — the summary reports `2, 18, 200, 2450` zero-drift-even words at `P = 4, 8, 12, 16`, `[E]` only); the phase conjuncts (`phaseOk`, `checkConsistentWord`, `prunePrefix`); `S87.survivorComplete 24 12`; any `2^24` reduction — the `2^P` enumeration stays exponential (§7 U4). Nor does it "refute `s106_open`": `s106_open` is the **residue-2** sufficiency, it is **true**, and `[S110]` closed it (§6 E2).

**AXIOM PROFILE** — `[]` **6** (`s112_drift_nonzero_component`, `s112_eval_24_mod4`, `s112_eval_zero_count_even`, `s112_eval_zero_candidateGeom_false`, `s112_even_not_candidateGeom_witness`, `s112_even_not_sufficient`) · `[propext]` **4** · `[propext, Quot.sound]` **4** · `choice` **0** · custom axiom **0** · `sorryAx` **0**.

### L5 `[BP148]` — `BP148PortVoltageFiberCardinality` (488 ls · `0d23e8967383`)

**PROVED (kernel).** `bp148_fiberCount_eq_binomial` (`:280`): `∀ N p, #\{w : length N | popcount = p\} = C(N,p)`, by a **first-bit Pascal induction** (`bp148_fiberCount_succ`, `:260`), not a `decide` over small `N`; hence `bp148_voltageFiber_eq_binomial` (`:356`, `voltageFiber N (N − 2p) = C(N,p)` under `p ≤ N`) and `bp148_voltageFiber_parity_zero` (`:376`, mismatched parity ⇒ fibre `0`). Extremal corollaries `bp148_voltageFiber_N` (`:390`, `= 1`), `_negN` (`:398`, `= 1`), `_zero_even` (`:406`, `= C(N, N/2)`), and `bp148_Q_extremal_iff` (`:418`) re-derived from this file's own tree.

**LICENSES** — the retired port quantity's fibres are **exactly binomial**, so `Q` carries exactly popcount's information (the `[BP144]` observation) **and** the fibre sizes are named; and a port signal whose fibre law is `C(N,p)` on the prefix popcount cannot be a monotone-immune event — which is the retirement, stated quantitatively rather than rhetorically.

**DOES NOT LICENSE** — any revival of Front B′: no `o(N)`, no sublinear, no highway or midpoint statement, and the file frames its own result as a **consequence** of the retirement. Nor a **totality** theorem `Σ_q voltageFiber N q = 2^N`: that identity is **not** in the file — the Lead's independent `Vec<(N),2>` check computed it (`[E]`, §5.4) — so it must not be quoted as kernel. Nor anything outside the uniform transport.

**AXIOM PROFILE** — `[]` **6** (`bp148_binomial_zero_right`, `bp148_binomial_zero_succ`, `bp148_witness_fiber_2_1`, `bp148_witness_binomial_4_2`, `bp148_witness_fiber_4_2`, `bp148_witness_Q_extremes`) · `[propext]` **6** · `[propext, Quot.sound]` **15** · `choice` **0** · custom axiom **0** · `sorryAx` **0**.

### L6 `[R144]` — `Round144RankUsedLadderSixSevenEight` (497 ls · `48f32e6019fc`)

**PROVED (kernel).** `r144_monotone` (`:181`): `∀ s m n, m ≤ n → rUsedUpTo s m ≤ rUsedUpTo s n` — **every state, every pair of horizons**, by iterating the re-derived `0`-or-`+1` step law (`r144_monotone_step`, `:157`) through `r144_nondecreasing` (`:170`). Twelve **two-point** thresholds (4 words × ranks 6/7/8, `:201`–`:256`), twelve `firstReachDec` leaves (`:291`–`:336`) over the window `List.range (40+1)` (`:268`), the symbolic bridge `r144_firstReachDec_iff` (`:276`), `r144_step_by_one_witness` (`:344`), `r144_ladder_inhabited` (`:351`), and the bundle `r144_master` (`:390`) which — **checkably** — includes the eight components and **not** the two open `Prop`s.

**LICENSES** — rank-used is **monotone in the horizon for every state**, so the `Round143` negative is sharpened: the missing ingredient for `blank`'s asymptotics is a **strict-increase density** statement, not monotonicity. And the ladder's **firstness** is now a kernel pair for 11 of the 12 cells: the threshold theorem supplies `T−1 ↦ k−1`, `T ↦ k`, and `r144_firstReach_*` supplies "no `N ≤ 40` reaches `k`", which covers every `N < T` whenever `T ≤ 40` — true for `blank`'s `28/30/38`, `sb`'s `29/31/39`, `tbd`'s `29/31/39` and `tb`'s `30/38`. **This is a genuine upgrade over round 33**, where `Round143` stated only `rUsedUpTo blank 38 = 8` and left "no earlier `N`" in a docstring (V6 §5.3).

**DOES NOT LICENSE** — a **linear lower bound** or **unboundedness** (`r144_blank_asymptotic_open` `:366`, `r144_blank_linear_lower_open` `:376`, both bare, never asserted, both with **real** statements — the round-33 forward rule honoured); any statement about states other than the four reference words in the threshold half; any growth **rate**. And the 12th cell needs one step the file does not state: `tb`'s rank-8 firstness at `N = 43` sits **outside the `[0,40]` window** (`T8_tb : Nat := 43`, `:144`), so the pair (window `N ≤ 40`, two-point `42 ↦ 7`) leaves `N = 41` uncovered by *those two* theorems; `r144_monotone` closes it in three lines (`rUsedUpTo tb 41 ≤ rUsedUpTo tb 42 = 7`) but **nobody wrote it**, so "tb's first-8 = 43" is *derivable*, not *stated* (§5.3, and it is this lane's own observation, not the module's).

**AXIOM PROFILE** — `[]` **26** (12 thresholds + 12 `firstReach` leaves + `r144_step_by_one_witness` + `r144_ladder_inhabited`) · `[propext]` **0** · `[propext, Quot.sound]` **5** · `choice` **0** · custom axiom **0** · `sorryAx` **0**.

### L7 `[CI98]` — `CaseI98Family19ClauseTable` (355 ls · `4b604cbc940c`)

**PROVED (kernel).** `ci98_band1_succ_not_band1` (`:169`): for `t ≥ 4`, a band-1 level has **no** band-1 successor in **any** of the four directions (`k98 t L = 1 → k98 t (L + lamPQ (a98 t) (b98 t) d) ≠ 1`), with the band inequalities `k98_eq1_ge` (`:145`) / `k98_eq1_le` (`:153`) and the cut lemmas `k98_r0`–`k98_r3` (`:130`–`:141`); the **0-axiom** inhabitant `ci98_band1_inhabited` (`:210`) at `(t, L) = (4, 39)`, `39 = 10·4 − 1`, with `S`-step → band 0 and `E`-step → band 2; `ci98_band1_keep_count_zero` (`:227`, "COUNTING, NOT COMPLETENESS"); `pred98_clause_count` (`:297`, `3+3+3+3 = 12`, by `decide` on the four list lengths); and **twelve** per-clause inhabitants at `t = 4` (`:306`–`:317`) plus one at `t = 5` (`:323`).

**LICENSES** — the family-19 (q = 9) band-1 **single-band-closure route is dead in the kernel**, which is the exact analogue of `[CI97]`'s q = 8 result; and the observation — measured, not inferred — that **none of the twelve published band-1 clauses is empty at `t = 4`**, so the "family 19 needs `t = 5`" story has nothing behind it in the only fragment that exists.

**DOES NOT LICENSE** — family 19 (`族 19 未证明，禁止计入族账`, `:72`); and specifically, **the q = 9 table does not exist**: `pred98_clause_count = 12` is a **count of declared clauses**, *not* a completeness statement about a multi-band successor table (`:293`–`:296`). Nor `FAM19_TMIN = 5` (extrapolation, §7 U2). Nor `cap98 = 31t − 3 + m98 t` as a theorem — BFS-derived `[E]`. Nor "`t = 5` is required", nor "`t = 4` suffices" — only that the twelve published clauses survive `t = 4`.

**AXIOM PROFILE** — `[]` **18** (`a98_spec`, `b98_spec`, `cap98_spec`, `ci98_band1_inhabited`, `pred98_clause_count`, the twelve `_t4` witnesses, `ci98_N_b1_r4_t5`) · `[propext]` **0** · `[propext, Quot.sound]` **8** · `choice` **0** · custom axiom **0** · `sorryAx` **0**.

### L8 `[GATE34]` — `scripts/gate_round34.py` + `GATE_TOOL_ROUND34.md` (2,865 ls · `41d6c1c2a5bc`)

**PROVED (tool, by execution — 转述, not re-run by this lane).** Per the round-34 record: `--selftest` → `SELFTEST_PASS=93/93` (POS 52/52, NEG 41/41), `SELFTEST_RECORDS_PER_CASE=1`, `SELFTEST_ENCODES_ARTIFACT=0`; `--ledger-remeasure` on a hand-written manifest → `BP146…lean lines=248 expected=287 … MISMATCH`, `LEDGER_MISMATCH=1`, exit 1 (and on `S110…lean lines=446 expected=446 MATCH`); `--archive-check` on round 34 → `MISSING_LOG=7`, exit 1; `--all --round 34` → `AGGREGATE_7: all_pass=0 partial=0 rejected=7`.

**LICENSES** — the audit layer can now (a) **name** a fake obligation, (b) **re-measure** a ledger cell against the bytes and exit nonzero, and (c) print its own counting convention instead of leaving it implicit. `FAKE_OBLIGATION` is **verdict-affecting** by design (§6 R1), which is what gives round 33's forward rule teeth.

**Why (b) exists — and the bytes that justify it.** `--ledger-remeasure` is not a generic nicety: it exists because *this campaign's own closeout tables carried a hand-copied number twice*. `BP146`'s line count was carried as **287** for two rounds; `wc -l` says **248**. Measured this wake: `scratch-codex/persist-bprime/BP146PortVoltageExtremalStructure.lean` = **248 lines / md5 `486837fd396e47dea5336e3a47171869`** (10,880 B), and `287` is exactly `scratch-codex/persist-bprime/BP145PortVoltageSlackBound.lean` = **287 lines / md5 `11eebb38a0b119d2660ed49c192f2ddc`** — a **sibling's** count, which is how the error was born. A wrong cell that appears in both a closeout table *and* a byte-verification table is indistinguishable from a measurement unless something re-measures it, which is the whole point of the flag. `expected` comes from the ledger, never from the file (`LEDGER_RULE`), so the tool cannot launder a stale ledger by reading the artifact it is auditing.

**DOES NOT LICENSE** — any mathematical claim whatsoever: `PASS` means "the six-part gate held", never "the mathematics is verified". Nor a single convention for `def : Prop`: `[GATE34]` grades **any** `def … : Prop` as at least a partial, so `--all --round 33` returns `all_pass=3 partial=4 rejected=0` where round 33's own ledger said 10/10 `PASS` — **both readings are defensible and they measure different things**, and neither retracts the other (§6 R1). Nor is its banner line (`AST_AUDIT … lines=2866`) a measurement: the file is **2,865** newline-bytes / 128,755 B (`wc -l`, `stat`), and the off-by-one is `len(own.split("\n"))` at `:1618` versus the correct `blob.count(b"\n")` in `measure_file`.

**AXIOM PROFILE** — not applicable (Python). No custom axiom, no `sorry`, no kernel content: a tool is not a proof.

### L9 `[F9C34]` — `scripts/fam_census_round34.py` + `F9_ROUND34.md` (1,660 ls · `c4a84b3bd6d3`)

**PROVED (external computation — 转述, no script executed by this lane).** `--all` twice → **95 PASS / 95** (75 positive, 20 negative), RC 0, byte-identical at `59445d67ddd2edf8f9469e6b603ce7b0` (`cmp` clean), recorded **with its command line**, per the rule adopted in round 34 (§6 R3). Axes: `m96` zero set **`{3,4}` over all integers**, `{3,4}` on `t ∈ [3,200]`, **`{4}`** on `t ∈ [4,200]`; `m96 t − m95 t = 0` on `[3,200]`; `cap96 t = 31t − 3 + m96 t`; `FAM19_TMIN = 5` labelled **EXTRAPOLATION** vs `FAM19_TMIN_published = 3` **MEASUREMENT**; the third **from-criterion** path reproducing all eleven `cutFree` rows with `k ∈ {1..8}` dead for `L ≤ 10` but **live at `L = 16`** (captured difference **4692**); and four **live** controls with three distinct captured counts (`inc_plus_one` 394, `mag_b_1` 802,184, `band_shift1` 394, `band12` 762,784, over 1,605,944 tests) plus two **dead** ones printed rather than deleted (`reverse_turn` 0, `inc_zero` 1,605,944 graded `SATURATED`).

**LICENSES** — "the family-19 extrapolation has no table behind it" is now a **two-source** conclusion: a Python census and a kernel-`decide` measurement (`[CI98]`) that never shared code reached it in the same round. Also: the round-31 `m86` lesson **replays** on `m96` (`t = 3` is a zero that the standing `4 ≤ t` hypothesis hides), and family 19's depth function is **literally** family 18's.

**DOES NOT LICENSE** — theorem status for any census number; `FAM19_TMIN = 5`; any family proof; and — the round-33 lesson, now on the other side — a liveness claim from a **saturated** control: `inc_zero` changes every cell and proves nothing (§5.4).

**AXIOM PROFILE** — not applicable (Python). All numbers `[E]`.

### L10 `[D6]` — `PREPRINT_V11_DELTA_V6.md` (595 ls · `f5c9e4a524b3`)

**PROVED (paper, self-consistency only).** Round 33's ten rows with `LICENSES`/`DOES-NOT-LICENSE` pairs, its Σ (`2,901 / 185 / 41 / 0 / 7`), its four refuted briefs, the `287 → 248` errata class, and two new methods rules.

**LICENSES** — round-33 facts **only**. Its Σ re-verifies cell-for-cell this wake: the seven round-33 modules sum to **2,901** lines, the seven round-33 logs to **41** `does not depend on any axioms` rows and **185** axiom rows total, and `Classical.choice` is **0** in all seven logs (`research/gate-logs-2026-12-10-round33/`, re-measured; §8.4).

**DOES NOT LICENSE** — any round-34 fact; and its Σ must never be substituted for this one (§8.4). In particular `[D6]`'s `C < 2` row says "open and its uniform-transport instance is false" — round 34 makes the *density* claim a theorem and leaves the `¬ obligation` **still a derivation** (§7 U1).

### 2.1 The ten pairs, in one table (so every citation is checkable at a glance)

| lane | LICENSES (cite) | DOES NOT LICENSE (cite) |
| :--- | :--- | :--- |
| `[A304]` | `∀L≥8`, ratio exactly 2 (`:317`), `43·2^(L−6)` (`:346`) | `n ≠ 5` (`:433`); `7→8` (`:429`); `C < 2` (`:421`); its own `:374` table as independent |
| `[A304b]` | state = first 8 bits (`:267`); automaton = cut-free (`:698`); `172·2^(L−8)` (`:815`) | two-sided SFT (`:899`–`:901`); window **minimality** (no theorem; `A307`); `367` as distinct states (`:850`) |
| `[A305]` | `= 2^L − 2^(L−2)` on `4≤L≤7` (`:561`); strict edge at 8 (`:721`) | `∀L` equality (`:787`/`:736`); `n ≠ 5`; `C < 2` (`:780`) |
| `[S112]` | exact residue-0 criterion (`:154`); even **not** sufficient, 0-ax (`:219`) | residue-0 sufficiency; which even words drift to 0; `s106_open` "false" (§6 E2) |
| `[BP148]` | fibres `= C(N,p)` (`:280`); parity-empty (`:376`) | any B′ revival; `Σ_q vf = 2^N` (**not** in file) |
| `[R144]` | monotone in horizon for **all** states (`:181`); ladder firstness 11/12 cells | linear bound (`:366`); unboundedness (`:376`); `tb`-8 **stated** firstness (`:144` + `:324`) |
| `[CI98]` | band-1 has no band-1 successor (`:169`); 12/12 clauses live at `t=4` (`:306`) | family 19; q = 9 table existence (`:293`); `FAM19_TMIN = 5`; `cap98` as theorem |
| `[GATE34]` | fake obligation named (`:1306`); ledger re-measured (`:1104`) | any math; `PASS` ≠ verified; its own banner line count |
| `[F9C34]` | `m96` zero set `{4}` under `4≤t`; `FAM19_TMIN=5` is EXTRAPOLATION | theorem status; a liveness claim from `SATURATED`; any family |
| `[D6]` | round-33 Σ only (re-verified, §8.4) | any round-34 fact; its Σ as this Σ |

### 2.2 Verbatim signatures (so every cell above is checkable)

```
[A304]  a304_doubling (L) (hL : 8 ≤ L) :
          (a296_cutFreeList 5 (L+1)).length = 2 * (a296_cutFreeList 5 L).length     -- :317
        a304_cutFree_count_closed (L) (hL : 8 ≤ L) :
          (a296_cutFreeList 5 L).length = 43 * 2 ^ (L - 6)                            -- :346
        a304_cutFreeList_succ_eq (hL : 8 ≤ L) : (cutFree (L+1)) = (map push false ++ map push true)
                                                                                      -- :287
        a304_consistency_table : [8,9,10,11,12].map len = [172,344,688,1376,2752]     -- :374
[A304b] a304b_run_eq_take8 (w : a296_Word L) : a304b_run w = (w.toList).take 8        -- :267
        a304b_automaton_eq_cutFree (w) : acceptPrefix (run w) = cutFreeBelowDec 5 w   -- :698
        a304b_matchAt_uniform_four_iff (b0…b7) :
          MatchAtUniform 4 (row4 …) ↔ cnt [b0,b2,b4,b6] = 2 ∧ cnt [b1,b3,b5,b7] = 2   -- :390
        a304b_count_from_eight (L) (hL : 8 ≤ L) : len = 172 * 2 ^ (L - 8)             -- :815
        a304b_total_live_states : (range 9).map len |>.sum = 367                      -- :862
        def a304b_MatchAtUniform (k : Nat) (p : Row) : Prop := …                      -- :279, PARAMETERISED
        def a304b_C_lt_2_not_licensed : Prop := …                                     -- :907, BARE, never asserted
[A305]  a305_cutFree_length_L_le7 (L) (h4 : 4 ≤ L) (h7 : L ≤ 7) :
          len = 2^L - 2^(L-2)                                                         -- :561
        a305_equality_region (L) (h4) (h7) : len * 4 = 3 * 2^L                        -- :569
        a305_not_equality_from_eight (L) (h8 : 8 ≤ L) : ¬ (len * 4 = 3 * 2^L)         -- :736
        def a305_MatchAtUniform (k) (p) : Prop                                        -- :267, PARAMETERISED
        def a305_C_lt_2_not_licensed : Prop                                           -- :780, BARE
        def a305_all_L_equality_not_licensed : Prop := ∀ L, 4 ≤ L → len*4 = 3*2^L     -- :787, BARE, refuted at :736
[S112]  s112_candidateGeom_iff (P) (w) (hP : P % 4 = 0) :
          candidateGeom P w = true ↔ countTrue w P % 2 = 0 ∧ wordDrift P w ≠ (0,0)     -- :154
        s112_even_not_sufficient :
          ¬ (∀ P w, P%4=0 → count even → candidateGeom P w = true)                    -- :219, 0 axioms
[BP148] bp148_fiberCount_eq_binomial (N p) : fiberCount N p = binomial N p            -- :280
        bp148_voltageFiber_eq_binomial (N p) (hp : p ≤ N) :
          voltageFiber N (N - 2p) = binomial N p                                      -- :356
        bp148_voltageFiber_parity_zero (N q) (hq : (q - N) % 2 ≠ 0) : vf N q = 0      -- :376
[R144]  r144_monotone (s : State) (m n : Nat) (h : m ≤ n) : rUsedUpTo s m ≤ rUsedUpTo s n
                                                                                      -- :181
        firstReachDec w k T := (List.range (40+1)).all (fun N => decide (N < T ↔ rUsedUpTo w N < k))
                                                                                      -- :268
        abbrev T8_tb : Nat := 43                                                      -- :144 (outside the window)
        r144_tb_threshold_eight : rUsedUpTo tb (T8_tb-1) = 7 ∧ rUsedUpTo tb T8_tb = 8  -- :241
        def r144_blank_asymptotic_open : Prop := ∀ k, ∃ N, k ≤ rUsedUpTo blank N       -- :366, BARE
        def r144_blank_linear_lower_open : Prop := ∀ N, N/8 ≤ rUsedUpTo blank N        -- :376, BARE
[CI98]  ci98_band1_succ_not_band1 (t L) (d) (ht : 4 ≤ t) (hk : k98 t L = 1) :
          k98 t (L + lamPQ (a98 t) (b98 t) d) ≠ 1                                     -- :169
        ci98_band1_inhabited : k98 4 39 = 1 ∧ k98 4 (39+lamPQ … .south) = 0 ∧ … .east = 2
                                                                                      -- :210, 0 axioms
        pred98_clause_count : #E + #N + #W + #S = 12                                  -- :297
        def pred98 (t L : Int) : Direction → Prop                                     -- :281, NOT counted by the pattern
```

---

## 3. The four decisions at full strength

Round 34's value is not four *refutations* (round 33 had those) but four **decisions** — two boundaries made exact, one false guess killed at 0 axioms, one obligation honestly *not* discharged.

### 3(a) Front A's two regimes, and why they are the same boundary

`|cutFree 5 L|` is `12, 24, 48, 96` at `L = 4..7` (= `3·2^L/4`, density `3/4`) and `172, 344, 688, …` at `L ≥ 8` (= `43·2^(L−6)`, density `43/64`). Three modules prove this from three directions, and — the point — **their boundaries coincide for one structural reason**: the live match checks are `k = 2` and `k = 4` only (odd `k` needs `cnt ev = cnt od = k/2` with `k` odd, `[A304b]`:340), the `k = 2` check reads bits `b0..b3`, the `k = 4` check reads bits `b0..b7`, and a check **reads a prefix only as long as the word is long enough to have it**. For `L ≤ 7` the odd half has `⌊L/2⌋ ≤ 3` bits, so `k = 4` cannot fire (`[A305]`:421) and only `k = 2` prunes — exactly `2^(L−2)` words (`[A305]`:250). At `L = 8` both halves reach 4, `k = 4` goes live, and `172 = 256 − 48 − 36 ≠ 192`. Hand arithmetic I re-did: `43·2^(L−6) = 172·2^(L−8)` (since `43·4 = 172`); `172/256 = 43/64`; `3·2^L/4` at `L = 4..7` = `12, 24, 48, 96`; `4·172 = 688 < 768 = 3·256`.

### 3(b) `[A304b]` — the mechanism, and the honest refusal to call it SFT

The transfer-matrix route did not merely re-prove `[A304]`. `a304b_run_eq_take8` (`:267`) says the automaton's state **is** the first eight bits, so cut-freeness is a **prefix condition of width 8** and `172·2^(L−8)` is *counting cylinders*, not induction. That is why the density is `172/256` and not something else, and it is why the `L ≤ 7` region is the *width-deficiency* regime rather than a coincidence. The file then refuses the over-claim in the same breath (`:899`–`:902`): the patterns are **anchored at the word start**, so this is **not** a two-sided subshift, `367`/`172` count **prefixes** rather than SFT states, and no minimality of `w = 8` is asserted. **That refusal is the correct one** and this delta adopts it: "the uniform-transport cut-free set is a width-8 anchored prefix condition" is licensed; "SFT", "two-sided", "shift of finite type", "minimal window" are **not**.

### 3(c) `[S112]` — a 0-axiom refutation, and the `s106_open` ledger move

The residue-0 sufficiency guess is **false**, and cheaply so: `(24, fun _ => false)` has even popcount `0`, north heading, drift `(0,0)`, and `candidateGeom = false` — `s112_even_not_sufficient` (`:219`) is **0 axioms** and inhabited on **both** sides (`:194` true, `:205` false). The criterion that survives is `even ∧ drift ≠ 0` (`:154`), which makes the two live residues read as one law: parity is forced by `P % 4`, drift is automatic at residue 2 and live at residue 0.

**The ledger consequence, stated because it is a change of status and not a remark:** round 31 put `S106.s106_open` — the *residue-2* sufficiency — on the OPEN list and called it "the one statement in that batch that might be false". It is **TRUE**, and `[S110]` (round 33) closed it: `s110_candidateGeom_of_residue2_odd`/`s110_candidateGeom_iff_odd_residue2` give `candidateGeom ⟺ odd popcount` at `P % 4 = 2`, non-vacuously because `wordDrift ≠ (0,0)` holds for **every** word there. So:

| item | round 31 | after round 34 | who closed it |
| :--- | :--- | :--- | :--- |
| `S106.s106_open` (residue **2** sufficiency) | **OPEN** ("might be false") | **DISCHARGED-TRUE** | `[S110]`:278 (round 33) |
| the residue-**0** analogue | **OPEN** (unstated) | **REFUTED** | `[S112]`:219 (round 34) |

This is, **by the round-34 record's own count** (`:6744`; I did not audit earlier rounds for a counterexample), the **first time this campaign closed an open `def : Prop` in either direction**, and it is worth being pedantic on both halves. The residue-2 item is **verifiably** a `def : Prop` (`scratch-codex/persist-b/S106CandidateGeomParityResidueTwo.lean:199`: `∀ P w, P % 4 = 2 → odd → candidateGeom = true`, with the file's own docstring explaining that only the drift conjunct was ever in doubt), so discharging it is a real ledger move. The residue-0 side is the opposite: `grep -E 'def +\w+.*: *Prop'` over `S106…lean` and `S108CandidateGeomAllResidues.lean` returns **no residue-0 `def : Prop` at all** — round 31 never named one — so what `[S112]` refutes is a **guess**, and the honest wording is "a natural sufficiency guess at residue 0 is false", never "an obligation was discharged". The residue-2 closure is also a *theorem about a filter*, not a family proof.

### 3(d) `[CI98]` — the honest fallback, and two disjoint sources agreeing

The brief asked for the family-19 `q = 9` clause table. The lane **did not write it**, and its reason is the right one (`:51`–`:63`): family 17's `pred90` table was itself derived by analogy plus BFS, BFS is evidence-layer, so a "complete" `q = 9` table written inside one `.lean` file would be *measuring its own unverified extrapolation*. Instead it delivered the band-1 no-self-loop theorem (`:169`), a 0-axiom inhabitant (`:210`), a **COUNTING** clause count (`:297`), and twelve `t = 4` inhabitants — i.e. the measurement that says **the twelve published clauses survive `t = 4`** — while declaring the full table OPEN.

The agreement is the finding: `[F9C34]` says `FAM19_TMIN = 5` is an **EXTRAPOLATION** and `FAM19_TMIN_published = 3` is a **MEASUREMENT**; `[CI98]` says the only existing fragment is inhabited at `t = 4`. A Lean lane and a Python census, disjoint authors and code, same conclusion in the same round. That is the strongest statement available **short of a kernel proof**, and it is *narrowing*, not discharge.

---

## 4. What round 34 adds

1. **Front A's count is closed-form at every `L ≥ 4`, at `n = 5`.** `43·2^(L−6)` for `L ≥ 8` (`[A304]`:346), `2^L − 2^(L−2)` for `4 ≤ L ≤ 7` (`[A305]`:561), with the ratio exactly `2` on the upper region (`[A304]`:317) and the edge strict (`[A305]`:736).
2. **The mechanism is a theorem, not a story.** The state is the first 8 bits (`[A304b]`:267), the automaton equals the census predicate (`:698`), so the count is a cylinder count and the window width is **constant in `L`** (`:815`).
3. **Front B is characterised on both live residues, and the natural guess is refuted at 0 axioms** (`[S112]`:154, `:219`), with round 31's `s106_open` moved OPEN → DISCHARGED-TRUE by `[S110]` and its residue-0 analogue OPEN → REFUTED by `[S112]` (§3(c)).
4. **Front C gains a universal theorem where a census was commissioned** (`[R144]`:181): monotonicity for every state, which converts "the asymptotics are open" from a hope into "the missing ingredient is strict-increase density".
5. **The ladder's firstness becomes a kernel pair for 11 of 12 cells** — a genuine tier promotion from round 33, where rank 8's firstness was `[E]` (V6 §5.3, `[R143]`). The 12th (`tb`, 43) is derivable in three lines via `r144_monotone` but **unstated**.
6. **Front B′ is retired quantitatively, with a binomial law** (`[BP148]`:280, `:376`) and no revival: the fibres of the retired port quantity *are* `C(N,p)`.
7. **Front D's single-band route is dead for `q = 9` too** (`[CI98]`:169), and the campaign now has **two independent sources** that the family-19 extrapolation has no table behind it (§3(d)).
8. **The audit layer can refuse a fake obligation and re-measure its own ledger** (`[GATE34]`:1306, `:1104`), and it **prints its convention** (`:25`) — the two mechanisms round 33's errata class needed.

---

## 5. Every round-34 number: theorem, or measurement?

### 5.1 Cut-free census, `L = 4..18` (and what enforces it)

| `L` | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
| :--- | -: | -: | -: | -: | -: | -: | -: | -: | -: | -: | -: | -: | -: | -: | -: |
| `len` | 12 | 24 | 48 | **96** | 172 | 344 | 688 | 1376 | 2752 | 5504 | 11008 | 22016 | 44032 | 88064 | 176128 |
| tier | `[K]` | `[K]` | `[K]` | `[K]` | `[KD]` | `[K]` | `[K]` | `[K]` | `[K]` | `[K]` | `[K]` | `[E]` | `[E]` | `[E]` | `[E]` |

`L = 4..7` is `[A305]`:561 (universal); `L ≥ 8` is `[A304]`:346 (universal); `L = 8` additionally has a 256-word `decide` (`[A304]`:367) and is `[A304b]`'s base point (`:808`). The `[E]` cells at `L = 15..18` are **转述** from the Lead's independent raw enumeration (`LEAD_INDEPENDENT_CHECK.md`:§2: `172·2^(L−8)` for `L = 8..18`, all eleven rows MATCH); they corroborate a theorem and are not its source. Arithmetic I re-did by hand: `172·2^(L−8) = 43·2^(L−6)`, each row double the previous, `96 = 2·48`, `172 ≠ 192`.

### 5.2 The mechanism numbers — all four are arithmetic, and they agree

| count | value | factorisation / derivation | who |
| :--- | -: | :--- | :--- |
| length-8 layer | 172 | `2^8 − 2^6 = 192` (the `k=2` exclusion, `[A305]`:250 at `L = 8`), minus **20** that the now-live `k=4` check also removes; equivalently `172 = 43·4` | `[A304b]`:808 (kernel `decide`), `[A304]`:367 (kernel `decide`) |
| live nodes, depths 0..8 | 367 | `1+2+4+8+12+24+48+96+172` | `[A304b]`:862 (kernel `decide` over the layer list) |
| `k = 2` survivors at `L` | `2^L − 2^(L−2)` | `2^(L−2)` killed, proved by base `L=4` + doubling | `[A305]`:250, `:561` |
| window width | 8 | both live checks read `b0..b7`; `k≤4` needs only 4 bits per half | `[A304b]`:267, `:390` |

I re-added `1+2+4+8+12+24+48+96+172 = 367` by hand and it closes. **The one number in this table that is *not* kernel is the "20"** in the parenthetical of the first row: `192 − 172 = 20` is my own subtraction from two kernel numerals (`[A305]`:561 at `L = 7` giving `96`, doubled; `[A304]`:367 giving `172`), and the file does not state "`k = 4` kills exactly 20 at `L = 8`". Do not quote it as a theorem.

### 5.3 `blank`'s and the other three words' first-hit ladder

| word | rank 6 | rank 7 | rank 8 | firstness tier |
| :--- | -: | -: | -: | :--- |
| `blank` | 28 | 30 | 38 | **`[K]` pair** (threshold `[R144]`:201/`206`/`211` + window `:291`/`295`/`299`) |
| `sb` | 29 | 31 | 39 | **`[K]` pair** (`:216`/`221`/`226` + `:303`/`307`/`311`) |
| `tbd` | 29 | 31 | 39 | **`[K]` pair** (`:246`/`251`/`256` + `:328`/`332`/`336`) |
| `tb` | 30 | 38 | **43** | ranks 6,7 `[K]` pair; rank 8 **derivable, not stated** |

`T8_tb = 43` (`:144`) is **outside** the `List.range (40+1)` window (`:268`), so `r144_firstReach_tb_eight` (`:324`) certifies only `∀ N ≤ 40, rUsedUpTo tb N < 8`; the two-point theorem (`:241`) gives `42 ↦ 7` and `43 ↦ 8`; `N = 41` is covered by **neither**, and only by `r144_monotone` (`:181`) plus `42 ↦ 7`. So "`tb`'s first-8 is 43" is a **three-line kernel corollary nobody wrote** — reported here as this lane's derivation (`[K]`-derivable, `[K]`-unstated), which is the *reverse* of round 33's defect (there the statement was written and the window half was missing; here the window half insists on `≤ 40` and the point half sits at 43). **Nothing in the module is `[E]` for this table** — unlike V6 §5.3, where `blank`'s rank-8 firstness was measured.

### 5.4 Numbers that are **not** theorems

| number | where | tier | why |
| :--- | :--- | :--- | :--- |
| `88064`, `176128` at `L = 17, 18` | `LEAD_INDEPENDENT_CHECK.md`:§2 | `[E]` | Lead's raw enumeration; corroborate `[A304]`:346 |
| "7 bits are not enough" (`40` disagreeing pairs at `L = 8`) | `LEAD_INDEPENDENT_CHECK.md`:§2 | `[E]` | this is `A307`'s round-35 target, **not** a theorem; probe script `a304_transport_reuse.py` |
| first `L` at which `|cutFree 5 L|·b^L > a^L`, and `0 failures` for `b ≤ 199` | `LEAD_INDEPENDENT_CHECK.md`:§1 | `[E]` | the `C < 2` **refutation's evidence**; `A306` unwritten (§7 U1) |
| `2, 18, 200, 2450` zero-drift-even words | `[S112]` summary:§1 | `[E]` | not in the module; the module proves the criterion, not the count |
| `Σ_q vf(4,q) = 16 = 2^4` | Lead's independent check | `[E]` | **totality is not in `[BP148]`**; only the per-fibre law (`:356`) and parity-zero (`:376`) are |
| `m96` zero sets, `m96 − m95 = 0`, `cap96 = 31t−3+m96`, `4692`, `39340` | `[F9-34]`:50–`:231` | `[E]` | no census script executed by this lane |
| `394 / 802,184 / 394 / 762,784 / 0 / 1,605,944` controls | `[F9-34]`:277–`:287` | `[E]` | sensitivity checks; `inc_zero` is `SATURATED`, i.e. **not** liveness |
| `SELFTEST_PASS=93/93`, `MISSING_LOG=7`, `LEDGER_MISMATCH=1` | `[GATE34]` runs | tool | record audit only, re-run by the Lead, 转述 here |
| `1,605,944 = 8·Σ_{t=4}^{200}(10t−1)` | `[F9-34]`:57 | `[E]` | hand-checkable: `10·20,094 − 197 = 200,743`; `8·200,743 = 1,605,944` ✓ |
| `A304`'s `[172,344,688,1376,2752]` row | `[A304]`:374 | **`[K]` but not independent** | built **from** `:346`; a self-consistency check, never a measurement |
| `L = 19, 20` census values | `LEAD_INDEPENDENT_CHECK.md`:§2 | `[K]`-derived, `[E]`-unmeasured | the Lead says so explicitly: the window lemma forces them, raw enumeration did not reach them |

---

## 6. ERRATA — round 34's four Lead errors, and the three rules they produced

Four rows: **four Lead errors** (E1–E4), all caught by lanes or by the Lead's own re-measurement, **none entering a proof**, each with its evidence location. Then three rules (R1–R3) that are *new this round*.

| # | 原句 (as written) | 错在哪 | 更正 | 证据位置 |
| :-: | :--- | :--- | :--- | :--- |
| E1 | P6 brief: blank's ladder `28/30/38`, phrased so that the ladder reads **uniform across words** | it is not uniform: `tb`'s rank-8 first hit is `N = 43`, **outside the `[0,40]` scan window the brief implied** | the lane **proved inside the window** (`∀ N ≤ 40, rUsedUpTo tb N < 8`, `[R144]`:324 + `:276`) and stated `43` as a two-point theorem **outside** it (`:241`, `:144`) instead of widening the scan silently | `research/CAMPAIGN_STATE.md`:**`:6705`** (third acceptance, "My brief carried blank's `28/30/38` and implied the ladder was uniform") and `:6841`(i); bytes `[R144]`:142–`:145` (`T8_blank/T8_tb/T8_tbd = 38/43/39`), `:268` (`List.range (40+1)`) |
| E2 | round-31 record: `S106.s106_open` is "the one statement in that batch that **might be false**" | it is **true**; `[S110]` closed it in round 33 at `P % 4 = 2`, non-vacuously. What fails is the **residue-0** analogue, which round 31 never named | `s106_open` moves **OPEN → DISCHARGED-TRUE** (by `[S110]`); the residue-0 analogue moves **OPEN → REFUTED** (by `[S112]`:219) | `[S112]`:66–`:71` (the passage that states the correction, quoting the brief's own wrong phrase verbatim), `research/CAMPAIGN_STATE.md`:**`:6744`** (fifth acceptance, the ledger move itself) and `:6841`(ii), and the residue-2 theorem itself `scratch-codex/persist-b/S110CandidateGeomDriveConjunct.lean`:278 |
| E3 | round-33 record, `[GATE33DOC]` cell: md5 `eaa0ad1e321161c6a694ac5114a3060b`, **1123 lines** | the digest was **wrong when written**; the bytes have been `eed18b333ab9af2bb9d19a9f1ce1b3b3` since the file's last write at `11:58`. A **wrong hash in a row whose every other cell is right** — a new errata class (the `287 → 248` class was a wrong *count*) | the cell is corrected in place with an ERRATA tag | `research/GATE_TOOL_ROUND33.md` measured this wake: **1,123 ls / 82,497 B / `eed18b333ab9af2bb9d19a9f1ce1b3b3`**; the original wrong cell survives at `research/CAMPAIGN_STATE.md`:**`:6490`** (the ERRATA tag), summarised at `:6841`(iii) |
| E4 | round-33 record, `[A302]` row: `def:Prop` **"2 (bare)"** | measured: **2 arity-aware, 1 bare**. The second declaration is the **parameterised** `def a302_MatchAtUniform (k : Nat) (p : Row) : Prop` — a predicate with a `Decidable` instance, not an obligation | **2 / 1**; the cell's *intent* ("bare obligation") and its *pattern* disagreed, and the pattern is authoritative | `scratch-codex/persist-a-width/A302CutFreeDoublingBreak.lean`:309 vs `:488`, re-measured this wake (533 ls, `3aaeeba697da365e5d3b49e5d700a9ff`); independently confirmed by `[GATE34]`'s `DEF_PROP all=2 bare=1 fake=0` and by `research/CAMPAIGN_STATE.md`:**`:6678`** and `:6841`(iv) |

**Note on E2's origin — the wrong sentence is *quoted inside the file that corrects it*.** `[S112]`:66–`:71` disambiguates in the body: `S106.s106_open` is the **residue-2** sufficiency, it is **true**, closed by `S110.s110_candidateGeom_of_residue2_odd`, and "the brief's phrase `S106 的 s106_open 方向确实不成立` is corrected accordingly" — i.e. the Lead's own wrong sentence is preserved verbatim as the object of the correction. The file's **header** carries the same content in compressed form (`:10`–`:14`: "… even popcount is **necessary but not sufficient** — the open residue-0 analogue of the `S106.s106_open` sufficiency direction is FALSE"), which is *correct* but **ambiguous if lifted alone**: it can be misread as "`s106_open` is false", which is exactly E2. This is a new, mild defect class — **a correct statement whose compressed header form reproduces the error it corrects** — and the rule it suggests is the one this document applies: quote a lane's correction from its body, never from its header, and never from a `.summary` alone.

**R1 — `FAKE_OBLIGATION` is verdict-affecting; a *real* `def : Prop` obligation is a flag, not a partial.** Adopted because round 34's `[GATE34]` grades **any** `def … : Prop` as at least `PASS_PARTIAL`, so `--all --round 33` returns `all_pass=3 partial=4 rejected=0` while round 33's ledger — correctly — says 10/10 `PASS`. Both readings are true of different things. The rule: a `def … : Prop := True` (a tautology dressed as an obligation) **must** move the verdict; a real bare obligation (`r144_blank_asymptotic_open` and friends) must **not**, because parking an open question as a bare `Prop` is this campaign's central honesty device and grading it down punishes the right behaviour. Round 35's `[GATE34]` successor must split them into two verdict inputs. **Evidence that the detector is not a `True`-substring grep:** it keeps `Truth`, `True ∧ False` and `by trivial` as *real* and passes `neg_fake_detector_does_not_overreach` (`research/CAMPAIGN_STATE.md`:**`:6664`**).

**R2 — a Σ is only a Σ over a *complete* row set.** Adopted because this round's own closeout prints `Σ 2,807+ lines` — the sum of the four rows that happened to carry line counts (`979 + 843 + 488 + 497`), with `—` in the other three cells. The true Σ over the seven modules is **3,852** (§8.5 #1). The `+` hedge is honest but insufficient: a later reader will take `2,807` as the round's size. Operationally, either fill every cell or print `Σ(4 of 7) = 2,807`.

**R3 — an archived digest is recorded as a `<command>` / `<md5>` pair, never as a bare hash.** Adopted after round 33's `3ec8be61…` vs `c8280f63…` false alarm resolved into "both are right, for `--all --quiet` and `--all` respectively, each byte-identical across two runs" (`research/CAMPAIGN_STATE.md`:**`:6686`** and `:6843`). Round 34's F9 digest is therefore stated with its command (`--all` twice → `59445d67ddd2edf8f9469e6b603ce7b0`), and this document states every census digest with its invocation (§0.4, §5.4).

**Also corrected this round, and not to be re-quoted from it:** `[D6]`'s Σ is a **round-33** Σ (2,901/185/41/0/7). It is correct for its own module set — re-verified cell-for-cell this wake (§8.4) — and **wrong for round 34's** (3,852/233/66/0/7). The two are not comparable and neither may be substituted for the other.

---

## 7. UNVERIFIED

### U1 — `A306` does **not** exist: `¬ a296_cutFreeCountingObligation` is a **Lead derivation**, not a theorem

The obligation is `scratch-codex/persist-a-width/A296CutFreeSurvivorType.lean:247` (271 ls): `∃ a b, b > 0 ∧ a < 2·b ∧ ∀ n L, |cutFree n L|·b^L ≤ a^L`. `[A304]`:346 makes the density **exactly `43/64`** for `L ≥ 8` at `n = 5`, so for any rational `C = a/b < 2` the quotient `(43/64)·(2/C)^L → ∞` and no such `C` bounds the family. **That argument is correct and it is not a theorem.** `find` for `A306*` returns **nothing**; `research/gate-logs-2026-12-10-round35/README.md` names `A306RefuteCutFreeCountingObligation.lean.log` as a round-35 expectation, and the round-35 archive contains only `README.md`, `LEAD_INDEPENDENT_CHECK.md` and `a304_transport_reuse.py` — no log, no module.

The current state of the derivation, so that round 35 gates against it rather than against prose: witness horizon `L = max 8 (2b)`, justified in `Nat` only; numerically checked by the Lead with `fractions` for every `1 ≤ b ≤ 199`, `1 ≤ a < 2b` → **0 failures**; sharpness at `a = 2b` never breaks for `b ≤ 29`, `8 ≤ L ≤ 24`, consistent with `172 ≤ 256` (`LEAD_INDEPENDENT_CHECK.md`:§1, `[E]`, **not re-run by this lane**). **Until `A306` is kernel-checked, no row of this document, and no row of any successor, may call `a296_cutFreeCountingObligation` "refuted" — file-level status is OPEN, mathematical status is decided, and the two must be printed separately.** This is the round's publication gate: the honest headline ("solved **and** its `C < 2` obligation refuted") is half kernel and half hand, and the second half is exactly `A306`.

### U2 — families **16, 17, 18, 19** are all unproved, and family **20** does not exist

* **16** — `64/64` class closures claimed, but **three assembly `def : Prop`s open**; a class count is not a family theorem.
* **17** — `12 of 72` fine + `12 of 12` coarse classes, with **`cap86` still BFS-derived `[E]`**, assembly obligations open.
* **18** — a **prefix** only; `caseI95_step_open` is **false as literally stated**, and `[CI97]`:124 makes the obstruction a kernel theorem.
* **19** — a **prefix** only. Round 34 **improved** the account (`[CI98]`:169 kills the single-band route in the kernel; twelve published clauses survive `t = 4`) and **did not** produce the `q = 9` table; `FAM19_TMIN = 5` remains an **EXTRAPOLATION** (§3(d)).
* **20** — `research/gate-logs-2026-12-10-round35/README.md` names `CaseI100Family20Prefix.lean` as a round-35 expectation. **No such file exists on disk.** No round-34 result mentions family 20; nothing in this document licenses any statement about it.

`FAM18_TMIN = 5` / `FAM19_TMIN = 5` remain extrapolations from a full table that only family 18 has.

### U3 — `r139_unicyclic_revisit_le_one_open` is still bare

`scratch-codex/persist-c/Round139RankOneRungNine.lean:757`: `∀ s N, rUsedUpTo s N = 1 → revisitCount s N ≤ 1`, never asserted. Round 34 added a **monotonicity** theorem (`[R144]`:181) that is adjacent but does **not** touch this `Prop`: monotonicity is about `rUsedUpTo` in `N`, not about `revisitCount ≤ 1`. The `N = 9` cell of the rank-1 corridor is empty (`:698`) and inhabited at `N = 9` by `tbBoard`, so emptiness is not vacuous — but the global obligation is unverified this round, as in rounds 32 and 33.

### U4 — the `2^24` enumeration is still exponential

`s112_candidateGeom_iff` (`:154`) removes the **heading-walk** factor inside `candidateGeom`: given `P % 4 = 0`, the heading is a popcount parity test and the drift nonzero-ness is a coordinate condition, so a candidate word can be *tested* in `O(P)` rather than by walking the ant. It removes **no exponent**: the drift condition still ranges over all `2^P` words, "which even words have zero drift" is not characterised (`[S112]`'s own does-not-license section), and `S87.survivorComplete 24 12` / `s93_no_consistent_word_24` / `¬ ConsistentWord 24 w` remain open. **`2^24` full enumeration is still infeasible and still not attempted.** The round-33 parity law (`[S108]`/`[S110]`) is unchanged.

### U5 — Daytona: shut down, and round 34 added **zero** new data

`research/daytona-2026-12-08/DAYTONA_SHUTDOWN_DONE.txt` = `2026-12-08T15:45:46Z`. **Measured this wake:** the newest file under `research/daytona-2026-12-08/` is still `SUMMARY.md` at **`2026-12-09 23:01`**, and no file in the directory has an mtime inside round 33 or round 34. The archive's eight `DIFFER` entries (`DAYTONA_CROSSCHECK_2026-12-09.md`) still govern how its prose figures may be quoted: **never cite an archive mtime as a job timestamp.** A stopped box is a paused instrument, not a result, and round 34 does not restate it as one.

### U6 — in-flight at snapshot time (round 35, a different round, ungated here and uncounted)

**No round-35 result enters this delta.** Round 34's window is its ten lanes; round 35's dispatch is `research/CAMPAIGN_STATE.md`:6851–:6919 (dispatch block `:6855`, first acceptance `:6905`) and its own archive README. Recorded only so the register is complete and so nothing in flight is mistaken for a result:

| item | measured at `13:58` | status |
| :--- | :--- | :--- |
| `A306RefuteCutFreeCountingObligation` | **absent** (`find` → nothing) | the release gate; §7 U1 |
| `A307CutFreeWindowWidthSharp` | **absent** | window **minimality** therefore stays `[E]` (§3(b)) |
| `S113LayerTableMinimalPeriodSelfContained` | 195 ls / 9,570 B / `25adef0a1839b1ddda944f88861c56f9` | 13:53; `.lean.log` 1,036 B + `.summary` 2,455 B (13:54) + `…lead-recompile.log` 555 B (13:55) exist in the round-35 archive, and the record claims `printed = 7/7` — **I did not gate it and did not re-run it**, and it is a round-35 row |
| `Round145RankUsedStrictIncrease` | 401 ls / 18,971 B / `5b4235c8e203e5e7466a7b0dc3fe6709` | 13:57, **no log in the round-35 archive** — mid-run, so counted nowhere (the round-32 `CaseI96` precedent: `ece8f45…` → `700d4c0b…` between two compiles) |
| `CaseI99`, `BP149`, `CaseI100` (family 20) | **absent** | dispatch rows are not files |

**Rules applied to this table:** a file with **no archived log** is counted nowhere; a log written **mid-run** is not a frozen artifact; and a lane's own `.summary` is a claim, not an observation. This is the same discipline that made round 34's Σ trustworthy, applied to the round this delta does **not** cover.

### U7 — unchanged from delta 6 §7 U6 (so the register stays complete)

`S87.survivorComplete 24 12`; `s93_no_consistent_word_24`; `¬ ConsistentWord 24 w`; the `2^24` enumeration; the meet-in-the-middle feasible set; `C < 2` for a richer map; `rUsedUpTo ≤ 3` in general form (**false**); the rank-1 corridor; family 17's assembly obligations with `cap86` `[E]`; and **every** family-18/19 obligation. **No row in this document licenses "family 18", "family 19", "a family-18/19 class" or "the eighteenth/nineteenth family".** Both source files repeat `族 1x 未证明，禁止计入族账`.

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
fake     : grep -cE '^\s*(noncomputable )?def +[A-Za-z0-9_]+.*: *Prop *:= *True *$' <module>   # plus a file-wide
           grep -nE ':= *True' <module>  # which returns NOTHING in all seven
Prop-fn  : grep -nE '^\s*(noncomputable )?def +\w+.*: *[A-Za-z0-9_. ]*→ *Prop' <module>
[]       : grep -c 'does not depend on any axioms'                  <log>
dep      : grep -cE 'depends on axioms'                             <log>
choice   : grep -c 'Classical.choice'                               <log>
rows     : grep -cE "^'[^']+' (does not depend on any axioms|depends on axioms:)" <log>
pext/quot: grep -c '\[propext\]' / grep -c '\[propext, Quot.sound\]' <log>
```

Logs are the seven files in `research/gate-logs-2026-12-10-round34/`. Every cell in 8.2 is **实测** (this lane, this wake). Nothing in 8.2 is copied from `research/CAMPAIGN_STATE.md`, from `[D6]`, or from a lane `.summary`.

### 8.2 Per-module digest — **all cells 实测**

| module | lines | bytes | md5 | thm | prints | `def:Prop` all | bare | fake | `[]` | `pext` | `quot` | `choice` | rows |
| :--- | -: | -: | :--- | -: | -: | -: | -: | -: | -: | -: | -: | -: | -: |
| `[A304]` | 441 | 20,438 | `a3c91201954d` | 25 | 25 | 0 | 0 | 0 | 2 | 7 | 16 | 0 | 25 |
| `[A304b]` | 979 | 42,541 | `a76ac017ae8d` | 63 | 63 | 2 | 1 | 0 | 5 | 28 | 30 | 0 | 63 |
| `[A305]` | 843 | 37,808 | `f95bfbb41799` | 47 | 47 | 3 | 2 | 0 | 3 | 8 | 36 | 0 | 47 |
| `[S112]` | 249 | 11,192 | `ba1bd81e9a99` | 14 | 14 | 0 | 0 | 0 | 6 | 4 | 4 | 0 | 14 |
| `[BP148]` | 488 | 21,002 | `0d23e8967383` | 27 | 27 | 0 | 0 | 0 | 6 | 6 | 15 | 0 | 27 |
| `[R144]` | 497 | 22,424 | `48f32e6019fc` | 31 | 31 | 2 | 2 | 0 | 26 | 0 | 5 | 0 | 31 |
| `[CI98]` | 355 | 17,312 | `4b604cbc940c` | 26 | 26 | 0 | 0 | 0 | 18 | 0 | 8 | 0 | 26 |
| **Σ** | **3,852** | **172,717** | — | **233** | **233** | **7** | **5** | **0** | **66** | **53** | **114** | **0** | **233** |

**Internal cross-checks, all passing:** `rows = [] + pext + quot` in every row (`25 = 2+7+16`, `63 = 5+28+30`, `47 = 3+8+36`, `14 = 6+4+4`, `27 = 6+6+15`, `31 = 26+0+5`, `26 = 18+0+8`); the column-wise totals agree (`66 + 53 + 114 = 233`); `thm = prints` everywhere (no `def`-printing module this round); `lines = 441+979+843+249+488+497+355 = 3,852` and `bytes = 20,438+42,541+37,808+11,192+21,002+22,424+17,312 = 172,717`, both closed by concatenation. **`choice = 0` in all seven modules** — verified both by `grep -c 'Classical.choice'` (0 in every log) and by the partition table closing exactly.

**Zero-axiom rows, named (实测 from the logs):** `[A304]` 2 = `a304_toList_length`, `a304_toBlock_eq` · `[A304b]` 5 = `a304b_toList_length`, `a304b_toBlock_eq`, `a304b_cnt_pair_eq_one`, `a304b_bnot_eq_true`, `a304b_run_inhabited` · `[A305]` 3 = `a305_cnt_pair_eq_one`, `a305_toBlock_eq`, `a305_toList_length` · `[S112]` 6 = `s112_drift_nonzero_component`, `s112_eval_24_mod4`, `s112_eval_zero_count_even`, `s112_eval_zero_candidateGeom_false`, `s112_even_not_candidateGeom_witness`, `s112_even_not_sufficient` · `[BP148]` 6 = `bp148_binomial_zero_right`, `bp148_binomial_zero_succ`, `bp148_witness_fiber_2_1`, `bp148_witness_binomial_4_2`, `bp148_witness_fiber_4_2`, `bp148_witness_Q_extremes` · `[R144]` 26 = the twelve `r144_{blank,sb,tb,tbd}_threshold_{six,seven,eight}`, the twelve `r144_firstReach_*`, `r144_step_by_one_witness`, `r144_ladder_inhabited` · `[CI98]` 18 = `a98_spec`, `b98_spec`, `cap98_spec`, `ci98_band1_inhabited`, `pred98_clause_count`, the twelve `ci98_*_b1_*_t4`, `ci98_N_b1_r4_t5`.

**Note on the `def:Prop` split — this round's convention lesson.** The **arity-aware** count is **7**: two parameterised `MatchAtUniform` predicates (`[A304b]`:279, `[A305]`:267 — predicates with `Decidable` instances, used as hypotheses), two `…_C_lt_2_not_licensed` **disclaimers** (`[A304b]`:907, `[A305]`:780), one **knowingly-false** over-generalisation (`a305_all_L_equality_not_licensed`, `:787`, refuted at `:736`), and **two genuine open obligations** (`[R144]`:366, `:376`). The **nullary** count is 5; the **fake** count is 0 — verified two ways, since a file-wide `grep -nE ':= *True'` returns no line in all seven modules. So the honest sentence is: *7 arity-aware, 5 nullary, 0 fake, of which 3 are disclaimers the files themselves refute and 2 are real open obligations.* Any future Σ that prints "`def:Prop` = 0" for round 34 is measuring only the fake column.

**One declaration the pattern does not count, and it should be said out loud:** `[CI98]`:281 declares `def pred98 (t L : Int) : Direction → Prop` — a **Prop-valued function of three arguments**, not a proposition. The arity-aware pattern (`… : Prop`) does not match it, `[GATE34]`'s `DEF_PROP` scan does not match it, and it is correctly **not** an obligation (it is the clause table's evaluator, used by `ci98_band1_keep_count_zero`). It is recorded here so that the count `0` for `[CI98]` is not read as "this file has no Prop-valued declaration".

### 8.3 Cells that are **转述**, not 实测 — kept separate on purpose

| cell | source | why not re-measured |
| :--- | :--- | :--- |
| `[GATE34]` `SELFTEST_PASS=93/93`, `MISSING_LOG=7`, `LEDGER_MISMATCH=1` | round-34 record, run by the Lead | running the tool is out of this lane's scope |
| `[F9C34]` `95 PASS`, `59445d67…`, `m96` zero sets, `4692`, controls `394/802,184/394/762,784` | `research/F9_ROUND34.md` (`6afafb4e0517`) | **no census script executed** by this lane |
| `L = 15..18` census values; "7 bits not enough" (40 pairs); `b ≤ 199` failures `0` | `LEAD_INDEPENDENT_CHECK.md`:§1–§2 | Lead's own probes; I checked only the closed-form arithmetic |
| `2, 18, 200, 2450` zero-drift-even words | `[S112]` `.summary`:§1 | not in the module; census is `[E]` |
| `Σ_q voltageFiber 4 q = 16` | Lead's independent check | **not a theorem in `[BP148]`**; I re-added it by hand only |
| Daytona `SUMMARY.md` mtime class | `research/daytona-2026-12-08/` | I read the directory listing only |

### 8.4 The five Σ numbers, and the ones they replace

**Round 34: 3,852 lines · 233 theorems · 66 zero-axiom rows · 0 `Classical.choice` · 7 arity-aware `def:Prop` (5 nullary, 0 fake).**

**Predecessor, re-verified this wake rather than trusted:** round 33 (`[D6]` §0.2) claims 2,901 / 185 / 41 / 0 / 7. Measured now from `scratch-codex/persist-{b,a-width,bprime,c,d}/*.lean` and `research/gate-logs-2026-12-10-round33/`: lines `446+267+533+676+433+315+231 = **2,901**`; axiom rows `43+14+36+41+23+15+13 = **185**`; `does not depend on any axioms` `9+7+6+3+3+10+3 = **41**`; `Classical.choice` **0** in all seven logs; and every one of `[D6]`'s eleven md5 cells reproduces (`b1d76523172a`, `acc15488685d`, `3aaeeba697da`, `98a6f6692ff3`, `51809aed4305`, `4b552b20d2f1`, `fb24175f72a7`, …). **`[D6]`'s Σ is correct for its own module set** — which is precisely why it must not be substituted for this one. Round 32 (`[D5]`:37, `:444`): 2,952 / 144 / 37 / 18 / 6 — a different module set again, and its 18 choice rows are `[CI96]`'s `omega`-over-`Int`.

The record's round-34 closeout states `Σ 233 theorems, 66 axiom-free rows, Σ 2,807+ lines`; my recount **agrees on the first two exactly** and **disagrees on the third** (#1 below), and adds the two cells the record did not state module-by-module (`def:Prop = 7/5/0` and `choice = 0`).

### 8.5 COUNT DISAGREEMENTS — **one**, plus three record-versus-bytes notes (two clean, one disclosed)

* **#1 — the round-34 Σ line count.** `research/CAMPAIGN_STATE.md`:6832 prints **`Σ 2,807+ lines`**. Measured from the bytes: **3,852**. The `2,807` is not an error of measurement but of **row coverage** — it equals `979 + 843 + 488 + 497`, the four rows of the closeout table (`:6821`–`:6827`) that carry a line count; `[A304]` (441), `[S112]` (249) and `[CI98]` (355) show `—` in that column and are therefore **silent in the sum**. `3,852 − 2,807 = 1,045 = 441 + 249 + 355` exactly. The `+` suffix is an honest hedge, but a Σ printed beside a table reads as that table's total, so I book it: **the round's line Σ is 3,852, over seven of seven rows**, and the rule is R2 (§6). Every other Σ cell in the same sentence (233 theorems, 66 axiom-free, zero `sorryAx`/`ofReduceBool`/`trustCompiler`/`choice`/`axiom`/`private theorem`/`native_decide`/`def : Prop := True`) **reproduces exactly**.
* **Note A (clean) — `[GATE34DOC]`'s digest.** Record `d4086e99d110`; measured `d4086e99d110acda1861da126ac6b595`, 779 lines / 63,200 B. **Match.** This is the cell that was wrong one round earlier in the `[GATE33DOC]` row (§6 E3), so it is worth saying that the class did not repeat.
* **Note B (clean) — `[GATE34]`'s own banner.** The record already discloses that `AST_AUDIT … lines=2866` exceeds `wc -l` by one (`2,866` vs **2,865**, 128,755 B, trailing newline): cause `len(own.split("\n"))` at `:1618` vs `blob.count(b"\n")` in `measure_file`. I confirm both numbers from the bytes and confirm that no verdict cell uses the wrong counter. **Recorded, not a discrepancy between record and bytes.**
* **Note C (benign, disclosed) — the record file moved under this delta.** `research/CAMPAIGN_STATE.md` was **6,849 lines / md5 `49e1d8ea…`** when this lane first read it, and **6,919 lines / md5 `f09d16e930520f0c467ed15ac20969bf`** at `13:55`, when the Lead appended the round-35 block. This is the **append** class, not the rewrite class: no round-34 line moved, and every citation this document makes into that file was re-resolved after the append (`:6490`, `:6664`, `:6678`, `:6705`, `:6744`, `:6821`, `:6832`, `:6841`). I record the pair rather than silently quoting the older digest — a digest quoted without its measurement time is not a reproducible claim, which is R3 one level up.

---

## 9. One licensed sentence

The following is the **only** sentence in this document offered as an externally quotable conclusion. Everything in §2 is conditional on its stated hypotheses and on the reader accepting the kernel; nothing in §7 is included.

> For the fixed uniform block transport at `n = 5`, the cut-free census satisfies `4·|cutFree 5 L| = 3·2^L` for `4 ≤ L ≤ 7` (indeed `|cutFree 5 L| = 2^L − 2^(L−2)`) and `|cutFree 5 L| = 43·2^(L−6)` for every `L ≥ 8`, with `|cutFree 5 (L+1)| = 2·|cutFree 5 L|` on the upper region and a strict, proved boundary at `L = 8`; the mechanism is that cut-freeness below 5 is decided by the first eight bits, because the only live match widths are `2` and `4`, so the census is a count of anchored 8-bit prefixes rather than an induction — while the geometric candidate filter's popcount parity is necessary for every `P` and, at `P ≡ 0 (mod 4)`, sufficient only together with a nonzero drift, "even popcount suffices" being refuted by a kernel counterexample at `P = 24`; `blank`'s rank-used horizons at ranks 6, 7 and 8 are kernel two-point theorems at `28`, `30` and `38` with the "no earlier horizon" half also kernel, rank-used is monotone in the horizon for every state, the retired port quantity's fibres are exactly binomial coefficients, and a family-19 band-1 level has no band-1 successor in any direction for any `t ≥ 4` — none of which proves any family of Case I, closes any front, or turns the `C < 2` counting obligation into a theorem.

Every clause is one of the ten rows above; none of it is `[E]`; it makes **no** priority claim of any kind; and it asserts **no** closure of any front, family, obligation or `def : Prop`. In particular it does **not** say that the `C < 2` obligation is refuted in the kernel (§7 U1 — `A306` does not exist), that `n ≠ 5` has a closed form (§2 L1), that the cut-free set is a two-sided subshift or that its window is **minimal** (§2 L2 — `A307` unwritten), that families 18/19/20 are proved (§7 U2), that any bare `Prop` is decided (§8.2), that `tb`'s rank-8 firstness is *stated* rather than derivable (§5.3), or that family 19's `t = 5` is either required or refuted (§3(d)).
