# Preprint v11 — Appendix R, delta 8: round 35 absorbed

**Lane:** F10, round 36 (paper / delta). **Owned file:** this one, created. **No other file touched, renamed, edited, compiled or run** — no `.lean` written, no `.olean` read, no `lake build`, no `SingleBlackEarly`/`SingleBlackFull`, no gate tool executed, no census script executed. **Snapshot:** `2026-12-10 14:56 +08:00`, tag `v0.3.0-2026-12-10`, `release/v0.1-2026-12-08`. **The disk is still moving while this was written** (round-36 lanes are in flight, §7); anything whose mtime is after the snapshot is out of scope and is named as such, never absorbed.

**Predecessor:** `research/PREPRINT_V11_DELTA_V7.md` (487 ls, 77,595 B, md5 `1455279e867a2e7be9b8c90f4cda9e7a` — **re-measured this wake**, and it reproduces the round-35 record's cell at `research/CAMPAIGN_STATE.md:6925` exactly). Its §0–§9 skeleton, scope tags, `LICENSES`/`DOES-NOT-LICENSE` pairing, citation-key style and Σ discipline are carried forward in *shape*; **every number below is recomputed from bytes this wake**, none copied from `research/CAMPAIGN_STATE.md`. That file changed under this delta, so it is recorded as a measured pair (R3): at first read **7,146 ls / md5 `ac740f7f7c7f7a1e1fd8ccd94a882dac`**; at the snapshot **7,193 ls / md5 `281a2e681cd0bc2e66816538147d1686`**, mtime `14:52`. The growth is the round-36 block appended at `:7148`–`:7193` — an **append**, which cannot renumber, so every round-35 citation below was taken from the post-append bytes.

**Verbs used:** `wc`, `stat`, `md5sum`, `grep`, `sed`, `ls`, `find`, `date`, `diff`, `cat`, and **one** `python3 -c` call whose entire content was `sum()` over nine integers this lane had already measured (no repository file opened by it). Nothing was compiled, imported, or executed out of `scripts/`.

**What this is.** Round 35's **ten lanes** — **seven gated `.lean` modules**, **two tools**, **one paper artifact** — each with the quartet *what the kernel proves / what that licenses / what it does not license / its axiom profile*, plus the two things round 35 changed that a reader cannot reconstruct from the modules: the **relocation of `A306`** from "the release gate" to "the tail-only refutation" (§3), and the **five Lead errors** it produced (§4).

**What this is not.** Not a release; **nothing was published this round** (`research/CAMPAIGN_STATE.md:7191`). **No front is closed in the sense of a family theorem**: families 16, 17, 18, 19, 20 are all unproved (§6). **Front A is closed only in the sense §3 defines**, which is narrower than the published headline's phrasing and is the reason this document exists. No round-36 result enters it (§7).

---

## 0. Reading guide

### 0.1 Scope tags (unchanged since delta 1 §0.1)

`[K]` kernel theorem · `[K0]` kernel, axiom-free · `[KD]` kernel whose content is a finite `decide` · `[O]` open `def … : Prop` · `[E]` external computation, outside the kernel · `[?]` self-reported with no archived log · `[N]` no artifact. **`def : Prop` is never a theorem**, counted by the arity-aware pattern `^\s*(noncomputable )?def +\w+.*: *Prop`, with the nullary-only count printed beside it.

Round 35 has **six real `def : Prop` declarations** across its seven modules — one parameterised (`ci99AllClausesHold`, `scratch-codex/persist-d/CaseI99Family19Q9ClauseTable.lean:704`) and five bare (`r145_blank_unbounded_open`:274, `caseI100_step_open`:859, `caseI100_no_drift_open`:870, `caseI100_q10_full_linear_excess_open`:881, `a307_window_eight_sharp_all_n_not_licensed`:`scratch-codex/persist-a-width/A307CutFreeWindowWidthSharp.lean`:696) — and **zero fakes** (`:= True`: none of the seven modules contains the token pair, verified file-wide). A seventh hit is a **measurement artefact, not a declaration**: `A306RefuteCutFreeCountingObligation.lean:11` is a *docstring quotation* of `A296`'s obligation, indented inside the header, and the grep pattern cannot tell prose from a declaration (§5.3, PITFALL-3).

### 0.2 Citation key and the Σ spine (**recomputed this wake, not copied**)

| key | module (`scratch-codex/…`) | md5 (12) | lines | bytes | thm | prints | `[]` | `choice` |
| :--- | :--- | :--- | ---: | ---: | ---: | :-: | :-: | :-: |
| `[A306]` | `persist-a-width/A306RefuteCutFreeCountingObligation` | `2b3bc637d680` | 269 | 11,199 | 8 | 8 | 1 | 0 |
| `[A307]` | `persist-a-width/A307CutFreeWindowWidthSharp` | `b6b06d29d5b1` | 753 | 32,109 | 43 | 43 | 14 | 0 |
| `[S113]` | `persist-b/S113LayerTableMinimalPeriodSelfContained` | `25adef0a1839` | 195 | 9,570 | 7 | 7 | 3 | 0 |
| `[R145]` | `persist-c/Round145RankUsedStrictIncrease` | `fb72ed8a0078` | 395 | 18,927 | 19 | 19 | 12 | 0 |
| `[CI99]` | `persist-d/CaseI99Family19Q9ClauseTable` | `6781571f0ba7` | 911 | 50,618 | 99 | 99 | 95 | 0 |
| `[BP149]` | `persist-bprime/BP149VoltageBinomialTotal` | `c6609c167af7` | 351 | 15,385 | 19 | 19 | 5 | 0 |
| `[CI100]` | `persist-d/CaseI100Family20Prefix` | `ceb8a046ec5d` | 976 | 53,839 | 42 | 42 | 10 | **22** |
| **Σ** | — | — | **3,850** | **191,647** | **237** | **237** | **140** | **22** |

Every cell is **实测** (this lane, this wake) from the modules and the seven logs in `research/gate-logs-2026-12-10-round35/`, by the exact commands in §5.1. `thm = prints` in all seven rows **after** the comment-line guard of §5.3 (PITFALL-1), so every `#print axioms` row names a `theorem`. The Σ is **3,850 lines / 237 theorems / 140 zero-axiom rows / 22 `Classical.choice` rows / 6 real `def:Prop` (5 bare, 0 fake)**, and it **reproduces the round-35 closeout cell-for-cell** (`research/CAMPAIGN_STATE.md:7131`–`:7141`, summary line `:7143`) — the only round-35 Σ that is legal under the very rule round 35 adopted, because **no input cell is `—`** (§5.4). The `22` is not a defect and is not this document's discovery: it is disclosed in the same closeout sentence (`:7143`) and itemised in `research/gate-logs-2026-12-10-round35/CaseI100Family20Prefix.summary` — all 22 are `omega`-over-`Int` in one module.

### 0.3 The archive: complete, and one naming inconsistency

`research/gate-logs-2026-12-10-round35/` (`README.md` 22 ls) names **seven** expected `<Module>.lean.log` files; **seven exist, all non-empty**, `13:54`–`14:12`, plus seven summaries. `MISSING_LOG=0` for round 35 by inspection (`ls`), and no log was backfilled. All **45 axiom-family cells** in §5.2 come from those durable logs, not from `/tmp`.

**One record-versus-bytes note, new this round:** five lanes wrote `<Module>.lean.summary` (`A306`, `A307`, `Round145`, `BP149`) and three wrote `<Module>.summary` (`S113`, `CaseI99`, `CaseI100`) — the `README.md` asks for `<Module>.summary`, so the majority spelling is the non-conforming one, and a future `--archive-check` that keys on one spelling will report three phantom missing summaries. Recorded, not fixed: I do not edit a passing archive.

### 0.4 The two tools and the one paper artifact

| key | path | md5 (12) | lines | bytes | tier |
| :--- | :--- | :--- | ---: | ---: | :--- |
| `[GATE35]` | `scripts/gate_round35.py` | `4a5348a66245` | 3,261 | 150,987 | tool |
| `[GATE35DOC]` | `research/GATE_TOOL_ROUND35.md` | `fbde0037cbd0` | 1,311 | 106,847 | tool report |
| `[F9C35]` | `scripts/fam_census_round35.py` | `7afc867b1dbe` | 2,135 | 94,240 | `[E]` |
| `[F9-35]` | `research/F9_ROUND35.md` | `0439339f4b7f` | 742 | 43,476 | `[E]` |
| `[D7]` | `research/PREPRINT_V11_DELTA_V7.md` | `1455279e867a` | 487 | 77,595 | paper |
| ref | `scripts/gate_round34.py` | `41d6c1c2a5bc` | 2,865 | 128,755 | **byte-identical**, unchanged |
| ref | `artifact/frontiers-2026-12-10/persist-a-width/A306…lean` | `2b3bc637d680` | 269 | 11,199 | **byte-identical to `[A306]`** |

The last row is the one that matters for §3: **the tagged artifact's copy of `A306` is byte-identical to the current working copy**, so no correction was smuggled into the immutable snapshot. `[GATE35]`'s predecessor is unchanged at `41d6c1c2a5bcdde42900c78baaaf621a`, which is the property that makes the round-35 tool's re-grades of rounds 33 and 34 meaningful (`research/CAMPAIGN_STATE.md:6943`).

---

## 1. What round 35 is

Ten lanes, **`pi` DeepSeek only** (v4-pro ×7, flash ×3), **zero Codex, zero `antigravity` subagents**, on disjoint owned filenames with one `.summary` each, all gated by the Lead on bytes with the seven-part gate (`EXIT=0` **and** printed/total **and** an inhabited witness; `sorryAx` in the **log**; 0 `ofReduceBool`/`trustCompiler`/custom `axiom`/`private theorem`/`native_decide`; `def … : Prop := True` forbidden; no `lake build`). **Result: 10/10 PASS**, Σ **237 theorems / 140 axiom-free / 3,850 lines / 22 `choice`, all in one module**.

**The shape of the round, in one line:** Front A's last `def : Prop` became a **theorem with a negative truth value** (`[A306]`) and the 8-bit window became **minimal** (`[A307]`); round 31's last micro-gap closed (`[S113]`); Front C's missing ingredient was **written down and half-proved** (`[R145]`); Front D produced its **first `q = 9` table** (`[CI99]`) and a **family-20 prefix in the right parameter block** (`[CI100]`); Front B′ was booked as a **binomial object** (`[BP149]`); the audit layer learned to **refuse a fake obligation without punishing an honest one** (`[GATE35]`); and the census found that the refutation the campaign published was **not the shortest one** (`[F9C35]`), which forced the `A306` relocation of §3 and five errata (§4).

---

## 2. The round-35 delta: ten rows, ten quartets

Rows L1–L7 are the seven gated modules, L8–L9 the tools, L10 the paper artifact. Each row carries **exactly one** `LICENSES` / `DOES-NOT-LICENSE` pair, and every claim in either half ends in a `file:line` citation this lane re-`grep`-ed against the statement it names. §2.1 collects the pairs in one table, §2.2 gives the verbatim signatures.

### L1 `[A306]` — `A306RefuteCutFreeCountingObligation` (269 ls · `2b3bc637d680`)

**PROVED (kernel).** `a306_pow_succ_mul` (`:69`) and the pure-`Nat` **binomial step** `a306_binom` (`:79`) / `a306_add_one_pow_ge` (`:104`); the **explicit witness** `a306_exists_L_gt` (`:119`): for `b > 0` and `a < 2b` there is `L ≥ 8` (namely `L = max 8 (2b)`) with `172·2^(L−8)·b^L > a^L`; the headline `a306_cutFreeCountingObligation_false` (`:190`): **`¬ a296_cutFreeCountingObligation`**, obtained by substituting `[A304]`'s `172·2^(L−8)` into the obligation's own `∀ n L` at `n = 5`; the **sharpness** `a306_sharp_threshold` (`:209`): `172·2^(L−8)·b^L ≤ (2b)^L` for `L ≥ 8`, i.e. rate `2` never breaks because the whole content is `172 ≤ 256`; and two **inhabitants**, `a306_refutation_instance_L8` (`:227`, **0 axioms**, `(a,b) = (1,1)`, `L = 8`) and `a306_refutation_inhabited` (`:237`, `[propext]` only, `(1,1)` violated at `(5,8)`).

**LICENSES** — for the **uniform transport at `n = 5`**, the obligation `a296_cutFreeCountingObligation` is **false**, and it is false *for a proved reason that does not mention small `L`*: every `C = a/b < 2` is killed using only `L ≥ 8`, where the ratio is `(43/64)·(2b/a)^L → ∞`. Second, the **threshold is exactly `2` and the density constant is exactly `43/64`**: `C = 2` is not violated (`:209`), every `C < 2` is (`:190`), and `172·256 = 43·2^8 = 11,008` is the numeral that makes the two statements the same statement.

**DOES NOT LICENSE** — **not a minimal refutation**, and the file says so itself (`:260`–`:262`: the witness is "a sufficient (not minimal) choice … not to bound the smallest violating `L`"); **not any statement at `L < 8`** (`:257`–`:258`); **not `n ≠ 5`** (`:256`–`:257`: "No closed form is claimed for `n ≠ 5` or for `L < 8`"); **not any richer word→block map** (`:253`–`:255`: "the richer map is untouched"); **not a trajectory, highway or density-of-states claim** (`:249`–`:252`). And — the §3 point — it says nothing about the **constant** being forced at a single point: `a306_sharp_threshold` is about the *tail's* density, not about `|cutFree 5 1|`.

**AXIOM PROFILE** — `[]` **1** (`a306_refutation_instance_L8`) · `[propext]` **1** (`a306_refutation_inhabited`) · `[propext, Quot.sound]` **6** · `choice` **0** · custom axiom **0** · `sorryAx` **0**.

### L2 `[A307]` — `A307CutFreeWindowWidthSharp` (753 ls · `b6b06d29d5b1`)

**PROVED (kernel).** The **upper bound**, re-derived locally rather than imported (`:6`–`:10` explains why: `A304b`'s olean was absent): `a307_cutFree_eq_prefix8` (`:568`) proves for **every** `L` — not only `L ≥ 8` — that the decision equals the decision on `w.toList.take 8`, with the two-word corollary `a307_cutFree_eq_of_prefix8_eq` (`:581`). The **lower bound**: `a307_w1 = 11110000` is *not* cut-free (`:611`) while `a307_w2 = 11110001` *is* (`:615`), they agree on their first seven bits (`:607`), hence `a307_width_seven_not_enough_L8` (`:625`), lifted to `L = 10` (`:650`). The **headline** `a307_window_eight_sharp` (`:669`) conjoins the `∃`-witness with `∀ L1 L2` prefix agreement. The collapse lemma that makes it all one statement: `a307_cutFreeBelowDec_five_eq` (`:534`), "cut-free below 5 = no width-2 match **and** no width-4 match", resting on `a307_prefixMatchedDec_one_false` (`:518`) / `_three_false` (`:526`) (odd widths never match) and the width facts `a307_not_matchAt_uniform_two_of_lt4` (`:429`) / `_four_of_lt8` (`:447`).

**LICENSES** — for `n = 5`, the window is **exactly 8 and the claim is two-sided**: 8 suffices for every word of every length, and 7 fails at an explicit pair, in both directions of the disagreement (`:611` false, `:615` true), at two different lengths. Consequently the `43/64` density of `[A304b]` is not an artefact of a convenient window: no narrower anchored window can produce it.

**DOES NOT LICENSE** — **no count**: `[A307]` proves no census numeral at all (no `172`, no `43·2^(L−6)`); it licenses the *window*, not the table. **Not `n ≠ 5`** (`:684`–`:686`, and the bare `def` at `:696` records the unasserted `∀ n` form). **Not a two-sided subshift / SFT**: the patterns are anchored at bits `0..3` / `0..7` (`:687`–`:691`). **Not a trajectory statement** (`:692`). **Not "7 bits fail at every `L`"** — the lower bound is exhibited at `L = 8` and `L = 10`, not universally.

**AXIOM PROFILE** — `[]` **14** · `[propext]` **10** · `[propext, Quot.sound]` **19** · `choice` **0** · custom axiom **0** · `sorryAx` **0**.

### L3 `[S113]` — `S113LayerTableMinimalPeriodSelfContained` (195 ls · `25adef0a1839`)

**PROVED (kernel).** The layer table is a function of the two residues: `s113_layerTable_residue` (`:149`) and the function-level `s113_layerTable_residue_function` (`:157`) identify `s107_layerTable` with `s113_layerTable_reduced P c := s107_layerTable (P % 4) (c % 2)` (`:145`); the eight-value matrix is one `decide +kernel` leaf (`:166`, **0 axioms**). Minimality both ways: period 1 is **impossible** — `s113_period_one_impossible : ∃ N, s100_dirOf (N + 1) ≠ s100_dirOf N` (`:104`, **0 axioms**, witness `N = 0`, `:105`–`:106`); period 4 holds and periods 2 and 1 fail — `s113_minimal_period_four` (`:115`); and the `c`-direction is minimal at 2 — `s113_minimal_c_two` (`:129`). `s113_dirOf_evals` (`:93`) is the finite evaluation table, also 0-axiom.

**LICENSES** — round 31's micro-gap is closed **self-containedly**: the heading normal form has `P`-period exactly 4 and `c`-period exactly 2, both minimalities carried as `∃`-conjuncts, at `0`/`{propext, Quot.sound}` cost, with no new imports beyond the `S100`/`S107` chain.

**DOES NOT LICENSE** — the summary's own scope marker, which I re-read rather than paraphrased: **the trajectory/drift/phase conjuncts** of `candidateGeom`/`prunePrefix` (still positional per `S100`/`S96`); `S87.survivorComplete 24 12`; `s93_no_consistent_word_24`; `HighwayConjecture`/`Period104Conjecture`; and "any claim that an ant *trajectory* has period 4/2 or enters a highway". Also — the round-35 process lesson — it licenses **no witness by name**: the file's inhabited `∃` theorems are called `s113_period_one_impossible` and hide inside `s113_minimal_period_four`, so a name-regex non-vacuity check reports `WITNESS_ABSENT` here (L8, `:1540`–`:1542`).

**AXIOM PROFILE** — `[]` **3** (`s113_dirOf_evals`, `s113_period_one_impossible`, `s113_layerTable_matrix`) · `[propext]` **0** · `[propext, Quot.sound]` **4** · `choice` **0** · custom axiom **0** · `sorryAx` **0**.

### L4 `[R145]` — `Round145RankUsedStrictIncrease` (395 ls · `fb72ed8a0078`)

**PROVED (kernel).** The **equivalence, not a direction**: `r145_strict_iff` (`:120`) — `rUsedUpTo s N < rUsedUpTo s (N+1) ↔ (firstEdgeAt s N && !freshLand s N) = true` — for **every state and every horizon**, resting on `r145_nondecreasing` (`:130`). The three **corrected** two-points: `r145_blank_twopt_28` (`:142`, `27 ↦ 5`, `28 ↦ 6`), `_twopt_30` (`:147`, `29 ↦ 6`, `30 ↦ 7`), `_twopt_38` (`:152`, `37 ↦ 7`, `38 ↦ 8`), with the strict forms `r145_blank_strict_28/30/38` (`:157`/`:162`/`:167`) at **0 axioms** each. The full strict-index predicate over `[0,40]` as one `decide` leaf (`r145_blank_strictDec`, `:178`–`:180`; `_true` `:184`, **0 axioms**; `_iff` `:189`) and its complement `r145_blank_flat_at_others` (`:208`). The prefix ladder `r145_blank_prefix_reaches` (`:261`, `∀ k ≤ 8, ∃ N, k ≤ rUsedUpTo blank N`) and the two **inhabitants** `r145_blank_rank_nine` (`:281`, `N = 43`), `r145_blank_rank_ten` (`:286`, `N = 45`), `r145_ladder_inhabited` (`:292`), `r145_rank_ten_inhabited` (`:299`), plus the eight-conjunct bundle `r145_master` (`:320`).

**LICENSES** — rank-used strict increase is now a **characterisation**: a step gains a rank exactly when it is a non-tree step, so Front C's missing ingredient is not monotonicity (round 34's `[R144]`:181) but the **density of the strict set** — and that set is now pinned for `blank` on `[0,40]` as `{3, 7, 12, 14, 22, 27, 29, 37}` (`:48`, `:104`, kernel-checked as an equivalence at `:184`/`:189`). Second, the corrected first-hit ladder is kernel at **all three** of `blank`'s ranks 6/7/8, `0`-axiom, and the off-by-one is documented in the file (`:48`, `:104`).

**DOES NOT LICENSE** — **no unboundedness and no rate**: `r145_blank_unbounded_open` (`:274`) is a real bare `Prop`, never asserted. **No ladder above `k = 8`**: the ceiling at `:261` is self-imposed, not an obstruction — the same file contains `blank`'s ranks 9 and 10 at `N = 43, 45` (`:281`, `:286`), so `∀ k ≤ 10` is a few lines away and simply unwritten (recorded at `research/CAMPAIGN_STATE.md:7009`; §6). **The set itself is prose** (`:48`): what the kernel states is the *predicate equivalence* over `[0,40]`, not a `List` of eight numerals — do not quote `{3,7,12,14,22,27,29,37}` as a kernel enumeration. **Nothing about other states** beyond `r145_strict_iff`/`r145_nondecreasing`.

**AXIOM PROFILE** — `[]` **12** (the three `twopt`, the three `strict`, `strictDec_true`, `reachDec_true`, `rank_nine`, `rank_ten`, `ladder_inhabited`, `rank_ten_inhabited`) · `[propext]` **0** · `[propext, Quot.sound]` **7** · `choice` **0** · custom axiom **0** · `sorryAx` **0**.

### L5 `[CI99]` — `CaseI99Family19Q9ClauseTable` (911 ls · `6781571f0ba7`)

**PROVED (kernel).** A **full 88-clause** table by *mechanical extrapolation* of family 17's `pred90`: `ci99_clause_count_eq : ci99_clause_count = 88` (`:390`, `decide` over `(allClauses99 0 0).length`, `:388`); **86** of them inhabited at `t = 4` (`:665`); the **two** that are empty at `4` and inhabited at `5`, as `¬ ∃` theorems proved by `omega` rather than `decide`: `ci99_N_b3_B_empty_at_4` (`:684`) and `ci99_W_b2_empty_at_4` (`:694`); and the decidable-predicate pair that makes `min_t = 5` a **kernel two-point**: `ci99AllClausesHold` (`:704`, a real `∀`-membership-`→`-`∃` predicate), `ci99_all_hold_5` (`:707`) and `ci99_not_all_hold_4` (`:801`). Parameter block: `a99 = 11t − 1` (`:97`), `b99 = 10t − 1` (`:98`), `cap99 = 31t − 3 + m99 t` (`:99`, `:90`), `m99 4 = 0` (`:100`).

**LICENSES** — within the extrapolated candidate table, `min_t = 5` is **kernel**, and it is localised: the forcing pair is `N_b3_B` and `W_b2`, i.e. **bands 2 and 3**, while **all 40 of band 1's fine clauses hold at `t = 4`** — which is the parity refinement of `[CI98]`'s 12 coarse band-1 clauses and therefore agrees with round 34's finding rather than replacing it. That is a genuine sharpening of round 34's "the `q = 9` table does not exist" to "a candidate `q = 9` table exists, and its `t = 5` need is not in band 1".

**DOES NOT LICENSE** — **family 19 is not proved** (`族 19 未证明，禁止计入族账`); **the table is not complete** — `ci99_clause_count = 88` is **COUNTING, NOT COMPLETENESS**, and the file says the table is a mechanical extrapolation, *not* BFS-cross-checked, i.e. a candidate; `cap99 = 31t − 3 + m` stays BFS-derived `[E]`; and the two **counting defects** the record already books (`research/CAMPAIGN_STATE.md:7048`): `ci99_t4_empty_count : Nat := 2` (`:680`) is a **bare literal**, not a measurement of `ci99_t4_inhabited_flags`, and `ci99_empty_clauses := ci99_clause_count − ci99_t45_inhabited_count` (`:673`) makes `… = 0` (`:675`) a **subtraction**. The substantive statement is `ci99_all_hold_5` (`:707`), not those two numerals.

**AXIOM PROFILE** — `[]` **95** · `[propext]` **1** (`ci99_all_hold_5`) · `[propext, Quot.sound]` **3** (the two emptiness theorems and `ci99_not_all_hold_4`, via `omega` over `Int`) · `choice` **0** · custom axiom **0** · `sorryAx` **0**.

### L6 `[BP149]` — `BP149VoltageBinomialTotal` (351 ls · `c6609c167af7`)

**PROVED (kernel).** The **totality identities** that `[D7]` explicitly said were *not* in the file become theorems here: `bp149_fiber_total` (`:233`, `Σ_{p≤N} fiberCount N p = 2^N`), `bp149_voltageFiber_total` (`:250`, `Σ_{p≤N} voltageFiber N (N−2p) = 2^N`), with `bp149_binRow_eq_pow` (`:217`) as the instrument and the Pascal relation `bp149_binomial_absorption` (`:118`). Then `bp149_voltageFiber_eq_fiberCount_of_le` (`:245`), `bp149_fiber_mono` (`:268`, `2p < N → fiberCount N p ≤ fiberCount N (p+1)`), and the identification `bp149_Q_zero_iff` (`:288`, `bp143_Q w N = 0 ↔ 2·popcount w N = N`). Four inhabitants at **0 axioms**: `:303`, `:312`, `:317`, `:323`.

**LICENSES** — Front B′'s retired object is now booked **quantitatively and totally**: `Q` carries exactly popcount's information (`:288`), the fibres sum to `2^N` (`:233`, `:250`), and the fibre law is `C(N,p)` (`[BP148]`:280). "Retired" therefore has a number attached: the port signal is a linear re-encoding of a binomial statistic, at every finite `N`.

**DOES NOT LICENSE** — **no `o(N)`, no sublinear, no asymptotics, no highway or midpoint-word statement** (summary, `NOT license` paragraph); `bp149_fiber_mono` is monotonicity of **binomial coefficients** inside `2p < N`, **not** monotonicity of any port voltage in `N`; and nothing here revives Front B′. Also: this row **supersedes** `[D7]` §2 L5's "`Σ_q vf = 2^N` … is **not** in the file" — true of `[BP148]`, false of `[BP149]` — and the supersession is a *new theorem*, not a correction of `[D7]`.

**AXIOM PROFILE** — `[]` **5** · `[propext]` **2** (`bp149_binRow_cons`, `bp149_witness_voltage_total_4`) · `[propext, Quot.sound]` **12** · `choice` **0** · custom axiom **0** · `sorryAx` **0**.

### L7 `[CI100]` — `CaseI100Family20Prefix` (976 ls · `ceb8a046ec5d`)

**PROVED (kernel).** The **correct parameter block** at the only choice consistent with the registry: `a100 = 12t − 1` (`:81`), `b100 = 11t − 1` (`:82`), `c100_params := 12` (`:86`, `c100_params_spec : … = 12` at `:930`), `cap100 = 34t − 3 + m100 t` (`:89`), `o100` (`:99`), with the coefficient pair `11/12` explicit in the third open obligation (`:884`: `wordDrift P w = (11t − 1, −(12t − 1))`). Twelve band-1 **single-step run-reduction lemmas** `case100_{E,W}_b1_r{1,2,3}` and `case100_{N,S}_b1_r{2,3,4}` (verified: exactly **12** declarations by name), each kernel-closed by `omega`; the clause table `pred100` (`:306`) over four three-element lists with counts at `:316`–`:319`; `pred100_clause_count` (`:321`); and the explicit inhabitant `case100_E_b1_r1` at `(t, L, c) = (4, 47, false)`.

**LICENSES** — family 20's block is **`c = 12`, `q = 10`, `(12t−1, 11t−1)`**, and this is not a preference: `FamilyLadderRegistry.lean:68` fixes `famLadder n a b := ∃ t, 4 ≤ t ∧ a = (n−8)t − 1 ∧ b = (n−9)t − 1`, i.e. `c = n − 8`, so `n = 20` forces `c = 12` — and the brief's `c = 11` would force `q = 9`, contradiction. Second, family 20 has a **band-1 prefix of 12 reductions**, all inhabited at 0 or `omega` cost, which is the floor an assembly attempt can start from.

**DOES NOT LICENSE** — **family 20 is not proved** (`族 20 未证明，禁止计入族账`); **`pred100_clause_count` is COUNTING, NOT COMPLETENESS** — the multi-band `q = 10` successor table is OPEN; the three assembly obligations are bare `def : Prop` and **never asserted** (`:859`, `:870`, `:881`); and — **this lane's own finding, not in the record** — `caseI100_clause_count` (`:330`) is **the same statement as `pred100_clause_count` (`:321)`, character-for-character apart from the name** (verified by `diff`: the only differing line is `1c1`, the theorem name). Its docstring claims to count the twelve single-step class lemmas; its *statement* counts `east+north+west+southClauseCount100 = 12`, i.e. four clause-list lengths. So **`caseI100_clause_count = 12` is not a measurement of the twelve lemmas** — the twelve lemmas are measurable by name-count (which I did: 12) and nothing in the file connects the two numerals. This is the same class as `[CI99]`'s `ci99_t4_empty_count := 2` and should be booked with it (§6).

**AXIOM PROFILE** — `[]` **10** · `[propext]` **3** (`phi100_reduce`, `X100_low`, `c100_low`) · `[propext, Quot.sound]` **7** · `[propext, Classical.choice, Quot.sound]` **22** · custom axiom **0** · `sorryAx` **0**.

### L8 `[GATE35]` — `scripts/gate_round35.py` + `GATE_TOOL_ROUND35.md` (3,261 ls · `4a5348a66245`)

**PROVED (tool, by execution — 转述, not re-run by this lane).** From the four Lead invocations archived in the round-35 directory: `--selftest` → `SELFTEST_PASS=108/108` (`gate_round35.lead-selftest.log:111`), `SELFTEST_RECORDS_PER_CASE=1 (records=108 cases=108 distinct=108)` (`:114`), `ARTIFACT_CHECK literal_expectation_cases_all_pass=True (107/108 …)` (`:115`), `SELFTEST_ENCODES_ARTIFACT=0` (`:125`). `--all --round 34` → `AGGREGATE_7: all_pass=7 partial=0 rejected=0`, `GATE_VERDICT=ALL_PASS`, `DEF_PROP all=7 bare=5 fake=0`, `DEF_PROP_VERDICT_SPLIT fake_verdict_input=0 stated_flag_input=7` (`gate_round35.lead-all-round34.log:154`–`:174`). `--all --round 33` → `all_pass=6 partial=1 rejected=0` (`gate_round35.lead-all-round33.log:176`) with `fake_verdict_input=2` (`:166`) naming exactly `caseI97_family18_unproved` and `caseI97_pred95_band1_defect_unfixed`. `--module S113…` → `PASS_PARTIAL` with `! WITNESS_ABSENT` (`gate_round35.lead-module-S113.log:22`).

**LICENSES** — the round-34 forward rule **R1** is now implemented as a two-input verdict, and it fires **in both directions on real bytes**: the five real bare obligations are flags that leave the verdict alone (`DEF_PROP_VERDICT_SPLIT stated_flag_input=7`), while the two `:= True` placeholders in `scratch-codex/persist-d/CaseI97BandOneNoSelfLoop.lean:208`/`:212` — verified in source this wake — move a verdict to `PASS_PARTIAL`. That is the first time the rule has a *true positive* on an already-accepted module, and round 33's re-grade therefore changes from round 34's tool's `all_pass=3 partial=4` to `all_pass=6 partial=1` for a reason, not by drift. Second: `gate_round34.py` is byte-identical (`41d6c1c2a5bcdde42900c78baaaf621a`), so nothing already accepted was mutated to make its successor pass.

**DOES NOT LICENSE** — **any mathematical claim whatsoever**: `PASS` means the seven-part gate held. **Its own witness axis is defective and was found on an already-accepted module**: the axis is a name regex, `re.search(r"(?:^|[._])(witness|inhabited|nonvacuous)", nm)` (`scripts/gate_round35.py:1540`–`:1542`), so a genuinely inhabited `∃` theorem named `s113_period_one_impossible` is flagged absent and a vacuous theorem named `…_witness` would pass. It grades **identifiers**, not statements — the same `SELFTEST_ENCODES_ARTIFACT` disease the tool tests for everywhere else — and the fix is round-36 F8's brief (`research/CAMPAIGN_STATE.md:7171`). Nor does a `PASS_PARTIAL` **retract** anything: round 33's ledger and this verdict measure different things.

**AXIOM PROFILE** — not applicable (Python). A tool is not a proof.

### L9 `[F9C35]` — `scripts/fam_census_round35.py` + `F9_ROUND35.md` (2,135 ls · `7afc867b1dbe`)

**PROVED (external computation — 转述, no script executed by this lane).** `--all` twice → RC 0 both, **byte-identical at `fdcb43ade8449dd375c610628f920e18`** (`fam_census_round35.all.summary.md`:`<md5>` pair block; and `md5sum` this wake returns that digest for **all three** copies: `fam_census_round35.all.log`, `lead-run1.log`, `lead-run2.log`, 313 lines each). **Axis 1** (the arithmetic core): the obligation is refuted **at `L = 1`** for every admitted pair — `|cutFree 5 L| = 1, 2, 4, 8, 12, 24, 48, 96, 172, 344, 688, 1376, 2752` for `L = 0..12` (`fam_census_round35.all.log:44` = `F9_ROUND35.md:437`), so `L = 1` reads `2b ≤ a` against `a < 2b` (`log:74`–`:77`; `F9_ROUND35.md:110`–`:114`); 91 reduced rates with `b ≤ 12`, **89 breaking already at `L = 8`**, only `21/11` (`L = 9`) and `23/12` (`L = 10`) surviving to 8 (`F9_ROUND35.md:131`–`:133`); `C = 2` **never** breaks, `max_L(|cutFree 5 L|·b^L − (2b)^L) = 0` attained on `L ∈ {0,1,2,3}` (`:141`–`:146`); 46 pairs with `a/b ≥ 2` never break on `[0,40]` (`:72`). **Axis 2** (a fourth route): an integer automaton DP over the 8-bit class reproduces **17/17** rows, `L = 4..20` (`log:155`–`:171`, each printed `MATCH`), `AXIS 2 VERDICT: MATCH` (`log:202`). **Axis 3** (controls with teeth): five live controls counting **different objects** (`k2_only` 320, `k4_only` 768, `k1to8` 176, `k6_only` 1296, `reversed_word` 1784 captured of 4096), plus `reverse_turn` 0 printed as DEAD rather than deleted (`F9_ROUND35.md:247`–`:255`). **Axis 4**: `pred98_clause_count = 12` MEASUREMENT, `FAM19_TMIN` band-1 = 3 MEASUREMENT, full-table `= 5` **EXTRAPOLATION** (`:76`–`:78`).

**LICENSES** — the obligation is false **at `L = 1`, exactly, for every `a < 2b`, with no closed form and no census at all**; and, separately, the tail refutation of `[A306]` is corroborated by an implementation that shares no code with `A304`/`A304b`/`A307` (17/17 rows). It also licenses the **boundary measurement**: `C = 2` does not break, so the threshold `2` is not an artefact of strict inequality. **This is the finding of the round** and §3 is about it.

**DOES NOT LICENSE** — **theorem status for any census numeral**; the commissioned window alone is **not** a complete refutation — `(2b−1)/b` with `b = 51` (`101/51`) breaks only at `L = 41`, outside `[8,40]`, so `b ≤ 50` is the honest horizon (`F9_ROUND35.md:147`–`:153`); nothing above `L = 40`, `t = 200`, `b = 60`; no family proof; no liveness claim from a `SATURATED` row. And the file's own TIER is explicit: `EVIDENCE — external exact computation, not a theorem`.

**AXIOM PROFILE** — not applicable (Python). All numbers `[E]`.

### L10 `[D7]` — `PREPRINT_V11_DELTA_V7.md` (487 ls · `1455279e867a`)

**PROVED (paper, self-consistency only).** Round 34's ten rows with pairs, its Σ (`3,852 / 233 / 66 / 0 / 7`), its `COUNT DISAGREEMENT #1` (`Σ 2,807+` vs 3,852) that produced the round-35 forward rule, and its §7 U1 which stated in terms that `A306` **did not exist** and that no successor row may call the obligation "refuted" until it did.

**LICENSES** — round-34 facts only. Its Σ reproduces cell-for-cell this wake against the round-34 modules and logs; its `[A304]`–`[CI98]` md5 cells all reproduce.

**DOES NOT LICENSE** — **any round-35 fact**, and specifically **its own §7 U1 status is superseded this round**: `A306` landed (`:190`) and sits in the artifact byte-identically (§0.4), so "file-level OPEN, mathematical status decided" is now "file-level CLOSED-refuted, **tail-only**". That supersession is *not* an erratum: U1 was correct when written and it named its own discharge condition. Its Σ must not be substituted for this one, exactly as `[D6]`'s must not be substituted for `[D7]`'s.

### 2.1 The ten pairs, in one table (so every citation is checkable at a glance)

| lane | LICENSES (cite) | DOES NOT LICENSE (cite) |
| :--- | :--- | :--- |
| `[A306]` | `¬ obligation` at `n = 5` (`:190`); explicit `L = max 8 (2b)` (`:119`); `C = 2` never breaks (`:209`) | minimal refutation (`:260`); `L < 8` (`:257`); `n ≠ 5` (`:256`); richer map (`:253`); trajectory (`:249`) |
| `[A307]` | window 8 suffices for **all** `L` (`:568`); 7 fails at an explicit pair (`:625`); two-sided (`:669`) | any census numeral; `n ≠ 5` (`:684`); SFT (`:687`); trajectory (`:692`); `∀n` sharpness (`:696`) |
| `[S113]` | table = function of `(P%4, c%2)` (`:149`, `:157`); period 1 impossible (`:104`); 4 and 2 minimal (`:115`, `:129`) | trajectory/drift/phase; `S87.survivorComplete`; `s93`; `Highway`/`Period104`; witness-by-name (L8) |
| `[R145]` | strict ⟺ non-tree step, both directions (`:120`); `27→28, 29→30, 37→38` at 0 ax (`:142`/`:147`/`:152`); set over `[0,40]` (`:184`/`:189`) | unboundedness (`:274`); any rate; the set as kernel *data* (`:48`); `k > 8` (`:261`); states other than the four |
| `[CI99]` | `min_t = 5` inside the candidate table (`:707`, `:801`); the forcing pair is bands 2/3 (`:684`, `:694`); band 1 all `t=4` | family 19; completeness (`:388`–`:390`); `cap99` as theorem; `t4_empty_count` (`:680`); `empty_clauses` by subtraction (`:673`) |
| `[BP149]` | `Σ_p C(N,p) = 2^N` (`:233`); `Σ_p vf = 2^N` (`:250`); `Q = 0 ↔ 2·popcount = N` (`:288`) | any B′ revival; `o(N)`; monotone port voltage (`:268` is binomial); any asymptotics |
| `[CI100]` | family 20 is `c = 12`, `q = 10` (`:86` + `FamilyLadderRegistry.lean:68`); 12 band-1 reductions | family 20; completeness (`:321`); the three open props (`:859`, `:870`, `:881`); `caseI100_clause_count` as a lemma count (`:330` ≡ `:321`) |
| `[GATE35]` | `FAKE_OBLIGATION` verdict-affecting, fires both ways (`lead-all-round33.log:166`, `:176`); `gate_round34.py` unchanged | any math; `PASS` ≠ verified; its witness axis (`:1540`–`:1542`) |
| `[F9C35]` | refutation at `L = 1`, exact (`log:44`, `log:74`); `C = 2` boundary (`F9-35`:141); 17/17 fourth route (`log:155`) | theorem status; the window alone (`F9-35`:147); `L > 40` / `t > 200` / `b > 60`; any family |
| `[D7]` | round-34 facts and Σ only (re-verified) | any round-35 fact; and its own §7 U1 status, superseded by `[A306]`:190 |

### 2.2 Verbatim signatures (so every cell above is checkable)

```
[A306]  a306_cutFreeCountingObligation_false : ¬ a296_cutFreeCountingObligation        -- :190
        a306_exists_L_gt (hb : 0 < b) (hab : a < 2*b) :
          ∃ L, 8 ≤ L ∧ 172 * 2^(L-8) * b^L > a^L                                       -- :119
        a306_sharp_threshold (b L : Nat) (hL : 8 ≤ L) :
          172 * 2^(L-8) * b^L ≤ (2*b)^L                                                -- :209
        a306_refutation_instance_L8 : ∃ L, L ≤ 12 ∧ 172*2^(L-8)*1^L > 1^L              -- :227, 0 ax
[A307]  a307_cutFree_eq_prefix8 (w : a296_Word L) :
          a307_cutFree w = a307_acceptPrefix (w.toList.take 8)                         -- :568
        a307_cutFree_eq_of_prefix8_eq (w1) (w2) :
          w1.toList.take 8 = w2.toList.take 8 → a307_cutFree w1 = a307_cutFree w2     -- :581
        a307_window_eight_sharp :
          (∃ w1 w2 : a296_Word 8, …take 7 … ∧ cutFree w1 ≠ cutFree w2) ∧ (∀ L1 L2 …, …) -- :669
        a307_cutFreeBelowDec_five_eq (w) : cutFreeBelowDec 5 w = (!m2 w && !m4 w)      -- :534
        def a307_window_eight_sharp_all_n_not_licensed : Prop := ∀ n, …                -- :696 (BARE)
[S113]  s113_period_one_impossible : ∃ N, s100_dirOf (N + 1) ≠ s100_dirOf N            -- :104, 0 ax
        s113_minimal_period_four : (∀ N, dirOf (N+4) = dirOf N) ∧ (∃ N, …+2…) ∧ (∃ N, …+1…)
                                                                                       -- :115
        s113_layerTable_residue_function : s107_layerTable = s113_layerTable_reduced   -- :157
[R145]  r145_strict_iff (s : State) (N : Nat) :
          rUsedUpTo s N < rUsedUpTo s (N+1) ↔ (firstEdgeAt s N && !freshLand s N) = true -- :120
        r145_blank_twopt_28 : rUsedUpTo blank 27 = 5 ∧ rUsedUpTo blank 28 = 6          -- :142
        r145_blank_prefix_reaches (k) (hk : k ≤ 8) : ∃ N, k ≤ rUsedUpTo blank N          -- :261
        def r145_blank_unbounded_open : Prop := ∀ k, ∃ N, k ≤ rUsedUpTo blank N         -- :274 (BARE)
[CI99]  ci99_clause_count_eq : ci99_clause_count = 88                                  -- :390
        ci99_N_b3_B_empty_at_4 : ¬ (∃ L : Int, clauseN_b3_B 4 L = true)                -- :684
        ci99AllClausesHold (t : Int) : Prop := ∀ c, c ∈ allClauseFuns99 t → ∃ L, c L = true
                                                                                       -- :704 (PARAM)
        ci99_all_hold_5 : ci99AllClausesHold 5                                          -- :707
[BP149] bp149_fiber_total (N) : Σ_{p≤N} fiberCount N p = 2^N                            -- :233
        bp149_voltageFiber_total (N) : Σ_{p≤N} vf N (N − 2p) = 2^N                      -- :250
        bp149_Q_zero_iff (w) (N) : bp143_Q w N = 0 ↔ 2 * bp144_popcount w N = N          -- :288
[CI100] a100 (t) : Int := 12 * t - 1                                                    -- :81
        c100_params : Int := 12                                                        -- :86
        pred100_clause_count : e+n+w+s = 12                                            -- :321
        caseI100_clause_count : e+n+w+s = 12        -- SAME STATEMENT, different name     -- :330
        def caseI100_step_open : Prop := …                                             -- :859 (BARE)
```

---

## 3. `A306`'s relocation — the most important consequence of round 35

### 3.1 What F9 found, and why it is not a criticism of the module

`[F9C35]` proved, and `[A306]`'s own disclaimers do not contradict, that `a296_cutFreeCountingObligation` is false at **`(n, L) = (5, 1)`**:

```
|cutFree 5 1| = 2   ⟹   the obligation at (5,1) reads  2·b ≤ a   ⟹   a ≥ 2b,
which contradicts its own hypothesis  a < 2b.
```

The count is not an enumeration artefact: at `L = 1` the transported row is `ev = [b], od = []` (`A296CutFreeSurvivorType.lean:110`–`:114`), and **both live match widths are excluded by width alone** — `k = 2` needs four bits (`[A307]`:429), `k = 4` needs eight (`[A307]`:447), odd widths never match (`[A307]`:518, `:526`), and the `if 1 ≤ k` guard at `A296CutFreeSurvivorType.lean:131` is what leaves `k ∈ {1,2,3,4}` as the only candidates. So the kernel ingredients for `|cutFree 5 1| = 2` **already exist** in `[A307]` and `A296`; what no file contains is the numeral, or the instantiation. That is exactly round-36 P1's brief (`A308`, `research/CAMPAIGN_STATE.md:7163`), and the artifact's published "twice refuted" sentence currently rests on one theorem (`A306`) and one census (`[F9C35]`) — arithmetic, not kernel (§7 L1).

### 3.2 Two refutations, and exactly what each one authorises

| | **head** (`L = 1`) | **tail** (`L ≥ 8`, `[A306]`) |
| :--- | :--- | :--- |
| statement | `2b ≤ a` at `(n,L) = (5,1)` | `(43/64)·(2b/a)^L → ∞` for `L ≥ 8` |
| kernel status at this snapshot | **`[E]`** (`log:44`, `log:74`–`:77`); kernel ingredients in `[A307]`, numeral unwritten | **`[K]`** (`[A306]`:119, `:190`) |
| scope if small `L` is excused | **dies** — it *is* a small-`L` statement | **survives** — it never mentions `L < 8` |
| what it authorises | the obligation is false, **by instantiation**, for every admitted `(a,b)` | the obligation is false **by growth**, and `43/64` is the density that makes it quantitative |
| what it does not authorise | anything about asymptotics, density, or the number `43/64` | anything about minimality of the witness, or about `L < 8` |
| cost | one `decide` at `L = 1` plus the width lemmas | a binomial step (`:79`) plus `[A304]`:346 |

**Why `43/64` as a *threshold* only makes sense in the tail version.** At `L = 1` the census is *maximal*: `|cutFree 5 1| = 2 = 2^1`, density **1** (`log:44`); below `L = 4` nothing is pruned at all (`1, 2, 4, 8` at `L = 0..3`), and on `4 ≤ L ≤ 7` the density is `3/4` (`[A305]`:561). A "threshold density" is therefore a claim about the **asymptotic** ratio, and the only regime where the ratio is a constant strictly below `3/4` and strictly below `1` is `L ≥ 8`, where it is exactly `43/64 = 172/256` (`[A304]`:346; `43·4 = 172`, `172/256 = 43/64` — hand arithmetic I redid). The head refutation yields the constant `2` **as a pointwise obstruction**, and it would yield it even if the census were `2^L` forever; it says nothing about *how fast* a `C < 2` fails, which is the content of `(43/64)(2b/a)^L → ∞`. Conversely the tail statement is the one that survives the natural weakening "the obligation for `L ≥ 8` only" — a weakening the head cannot survive. **The two are independent, and neither dominates**: `[A306]` is *correct but not minimal*, and the `43/64` threshold belongs to it alone.

### 3.3 The status of the published artifact, stated precisely

- The GitHub Release body for `v0.3.0-2026-12-10` was **amended post-publication** with a "Post-publication sharpening" section stating the `L = 1` refutation, crediting the census, relocating `A306`'s value to the tail-only scope, and recording the `b = 51 / L = 41` window caveat (`research/CAMPAIGN_STATE.md:7119`).
- **The tag was not amended, and that is the discipline, not an oversight**: "a tag that can be edited is not a tag" (`:7121`). Verified from bytes this wake: `artifact/frontiers-2026-12-10/persist-a-width/A306RefuteCutFreeCountingObligation.lean` is md5 **`2b3bc637d6809fc159602b6d1a347072`**, identical to the working copy (§0.4).
- **Consequence a reader must not miss**: the immutable artifact's own README still carries the superseded framing — `artifact/frontiers-2026-12-10/README.md:18`, "the campaign's longest-standing Front-A open statement is a theorem with a negative truth value" — because a tag's README cannot be corrected either. Anyone quoting the artifact's headline is quoting a sentence the campaign has since relocated. The correction lives in the **mutable** release body, in §4 E4 below, and in round 36's `A308`.
- The DOI is `10.5281/zenodo.25035696`, concept DOI `10.5281/zenodo.24973140`, record created `2026-12-10T06:15:02Z`, five seconds after the Release at `06:14:57Z` (`research/CAMPAIGN_STATE.md:7078`; re-verified live at `:7152`, i.e. **by query, not by recall** — which is the point of E5).

---

## 4. ERRATA — round 35's five Lead errors

All five are **Lead** errors caught by a lane, by the census, or by the Lead's own re-measurement; **none entered a proof**, none is in a `.lean` file, and none changes a Σ. Column 3 is the part worth reading: each was caught by a *different* mechanism, and the mechanisms are the rules.

| # | 错误形式 (as written) | 如何被抓住 | 前线规则 (forward rule) | 证据 |
| :-: | :--- | :--- | :--- | :--- |
| E1 | round-34 closeout printed **`Σ 2,807+ lines`** | **F10, by re-measuring the seven modules** instead of summing the record's own cells: `2,807 = 979+843+488+497`, i.e. only the four rows whose line count was filled in; the three `—` rows (`A304` 441, `S112` 249, `CaseI98` 355) are 1,045 lines | **A `Σ` may not be written while any input cell is `—`.** Either fill every cell by measurement or print `Σ(4 of 7) = 2,807`; never a bare `Σ … +` | `research/CAMPAIGN_STATE.md:6921` (ERRATA tag) and `:6929` (acceptance of the finding); measured 3,852 = Σ of the seven (§5.2). The cell itself was **corrected in place** at `:6832`, so a reader who `grep`s `2,807` now finds only the two ERRATA tags |
| E2 | P4 brief: "`N = 28, 30, 38` 处 `rUsedUpTo blank N < rUsedUpTo blank (N+1)`" | **the lane refused it and proved the right thing**: at `N = 28, 30, 38` the values are **flat** (`6 = 6`, `7 = 7`, `8 = 8`); the strict steps are `27→28`, `29→30`, `37→38`, proved as 0-axiom two-points | **A brief that states a numeral pair must state the pair, not the horizon it lands on.** When a brief and a `decide` disagree, the `decide` wins and the header records the disagreement | `scratch-codex/persist-c/Round145RankUsedStrictIncrease.lean:142`/`:147`/`:152` (the corrected two-points), `:48` and `:104` (the off-by-one written up), `.lean.summary:§2`; `research/CAMPAIGN_STATE.md:7005` |
| E3 | P7 brief: "family 20: `c = 11`, `(11t−1, 10t−1)`, `q = 10`" | **the lane checked the registry against the brief and found the brief was family *19*'s block**: `c = 11 ⟹ q = 9`, and `(11t−1, 10t−1)` is `[CI98]`'s parameter block; the block is also **internally inconsistent** with `q = 10` | **A parameter block is identified by the registry, not by the family's name.** `c = n − 8` is the ladder, so `n = 20 ⟹ c = 12`; a brief that fixes `q` and `c` independently can hand a lane an impossible task | `scratch-codex/persist-d/FamilyLadderRegistry.lean:68` (`famLadder n a b := ∃ t ≥ 4, a = (n−8)t−1 ∧ b = (n−9)t−1`), `CaseI100Family20Prefix.lean:81`/`:82`/`:86` (the used block), its header `:14`–`:22` (the refusal, quoting the brief verbatim); `research/CAMPAIGN_STATE.md:7019` |
| E4 | round-34 close, and the **published** artifact: `C < 2` as "the campaign's longest-standing Front-A open statement" | **the census, not a lane**: `\|cutFree 5 1\| = 2` makes the obligation false at `L = 1` for every `a < 2b`, so as literally written it was **never plausible** — the tail was reasoned about, the statement was never instantiated at small `L` | **Instantiate a universal obligation at the smallest admissible value before calling it hard.** An "open problem" that a one-line instance refutes is a framing error, and the error of the five is the one that reached a publication | `research/F9_ROUND35.md:110`–`:114`; `fam_census_round35.all.log:44`, `:74`–`:77`; `research/CAMPAIGN_STATE.md:7111`–`:7123`; **`artifact/frontiers-2026-12-10/README.md:18` still carries the phrase, and cannot be edited** (§3.3) |
| E5 | release notes: the DOI was "**minted by the integration**", written **before** the number was known | **the Lead queried `zenodo.org/api/records/25035696` afterwards** and got the actual DOI plus the creation timestamp; the sentence was then replaced in the mutable release body | **A DOI, a hash, or a record number is quoted only after a query, and the query is recorded with the value** — the same rule (R3) round 34 adopted for digests, applied to identifiers of record | `research/CAMPAIGN_STATE.md:7078` (the admission and the query), `:7152` (round 36 re-verified it **live** rather than recalling it) |

**Two things the five errors have in common, said once.** (a) **Four of the five are claims about numbers that were never re-measured** — a Σ, a step index, a coefficient, a count at `L = 1`. Only E5 is a claim about an *external identifier*. (b) **Every one was caught by a party other than the one that wrote it**, and three of the five (E1, E2, E3) were caught by a lane whose brief *contained* the error. That is the argument for `LICENSES`/`DOES-NOT-LICENSE` pairs and for lane autonomy, and it is why this delta cites bytes rather than the record.

**One correction to the errata register itself, in the other direction.** `[D7]` §7 U1 said no successor row may call `a296_cutFreeCountingObligation` refuted "until `A306` is kernel-checked". It now is (`[A306]`:190, gated, in the artifact). So the *file-level* status changes this round — not because anything in `[D7]` was wrong, but because U1 named its own discharge condition and that condition was met.

---

## 5. Σ digest appendix (recomputed, with 实测 / 转述 labels on every cell)

### 5.1 Method — the exact commands, so any cell can be re-derived

```
lines    : wc -l <module>
bytes    : stat -c%s <module>
md5      : md5sum <module>
thm      : grep -cE '^(private |protected )?(theorem|lemma) ' <module>      # GUARDED, see PITFALL-1
prints   : grep -c '^#print axioms' <module>
def:Prop : grep -cE '^\s*(noncomputable )?def +[A-Za-z0-9_]+.*: *Prop' <module>   # arity-aware
bare     : grep -cE '^\s*(noncomputable )?def +[A-Za-z0-9_]+ *: *Prop' <module>    # nullary only
fake     : grep -cE '^\s*(noncomputable )?def +[A-Za-z0-9_]+.*: *Prop *:= *True *$' <module>
zero-ax  : grep -c  'does not depend on any axioms'   <log>    # FORM A
dep      : grep -cE 'depends on axioms'               <log>    # FORM B (prefix of FORM A's negation only)
rows     : grep -cE "^'[^']+' (does not depend on any axioms|depends on axioms:)" <log>
choice   : grep -c  'Classical.choice'                <log>
sorry    : grep -c  'sorryAx'                         <log>    # see PITFALL-2
partition: grep -oE "\[[^]]*\]" <log> | sort | uniq -c           # the closure check
```

**Both zero-axiom forms are counted, and they are mutually exclusive as emitted by Lean**: a row either says `does not depend on any axioms` (FORM A) or `depends on axioms: [...]` (FORM B). `rows = A + B` per module is the closure condition, and it holds in all seven (§5.2). Logs are the seven files in `research/gate-logs-2026-12-10-round35/`.

### 5.2 Per-module digest — **all cells 实测 this wake**

| module | lines | bytes | md5 (12) | thm | prints | `[]` A | dep B | rows | `[p]` | `[p,Q]` | `[p,choice,Q]` | `choice` | `sorry` |
| :--- | -: | -: | :--- | -: | -: | -: | -: | -: | -: | -: | -: | -: | -: |
| `[A306]` | 269 | 11,199 | `2b3bc637d680` | 8 | 8 | 1 | 7 | 8 | 1 | 6 | 0 | 0 | 0 |
| `[A307]` | 753 | 32,109 | `b6b06d29d5b1` | 43 | 43 | 14 | 29 | 43 | 10 | 19 | 0 | 0 | 0 |
| `[S113]` | 195 | 9,570 | `25adef0a1839` | 7 | 7 | 3 | 4 | 7 | 0 | 4 | 0 | 0 | 0 |
| `[R145]` | 395 | 18,927 | `fb72ed8a0078` | 19 | 19 | 12 | 7 | 19 | 0 | 7 | 0 | 0 | 0 |
| `[CI99]` | 911 | 50,618 | `6781571f0ba7` | 99 | 99 | 95 | 4 | 99 | 1 | 3 | 0 | 0 | 0 |
| `[BP149]` | 351 | 15,385 | `c6609c167af7` | 19 | 19 | 5 | 14 | 19 | 2 | 12 | 0 | 0 | 0 |
| `[CI100]` | 976 | 53,839 | `ceb8a046ec5d` | 42 | 42 | 10 | 32 | 42 | 3 | 7 | **22** | **22** | 0 |
| **Σ** | **3,850** | **191,647** | — | **237** | **237** | **140** | **97** | **237** | **17** | **58** | **22** | **22** | **0** |

**The three columns close, twice over.** Column-wise: `140 + 97 = 237 = prints`; `17 + 58 + 22 = 97 = dep`; `22 ⊆ 22` choice-rows (all in one module, all `[propext, Classical.choice, Quot.sound]`); `sorry = 0` as axiom rows. Row-wise, `rows = A + B` holds in every module (`8 = 1+7`, `43 = 14+29`, `7 = 3+4`, `19 = 12+7`, `99 = 95+4`, `19 = 5+14`, `42 = 10+32`), and line/byte Σs close by concatenation (`269+753+195+395+911+351+976 = 3,850`; `11,199+32,109+9,570+18,927+50,618+15,385+53,839 = 191,647`, computed twice — once by hand on paper, once by the `sum()` call disclosed in the header).

**Zero-axiom rows, named (实测 from the logs):** `[A306]` 1 = `a306_refutation_instance_L8` · `[A307]` 14 = `exists_cons_four/eight`, `toList_length`, `evOd_od/ev_length_le_half`, `evOd_cons_eight`, `cnt_pair_eq_one`, `decide_congr`, `toBlock_eq`, `pref_row_eq_row2/row4`, `match2List_eq_false_of_lt4`, `match4List_eq_false_of_lt8`, `w1_10_agree_seven`, `w2_cutFree`-family leaves (the log's 14 FORM A rows are the `a307` leaves printed at `:707`–`:749`) · `[S113]` 3 = `s113_dirOf_evals`, `s113_period_one_impossible`, `s113_layerTable_matrix` · `[R145]` 12 = the 3 `twopt`, the 3 `strict`, `strictDec_true`, `reachDec_true`, `rank_nine`, `rank_ten`, `ladder_inhabited`, `rank_ten_inhabited` · `[CI99]` 95 = the 88 `ci99_*_inhabited` witnesses + 3 count lemmas + `a99_spec`, `b99_spec`, `cap99_spec`, `m99_4` · `[BP149]` 5 = `sum_map_cons`, `sum_map_congr`, `witness_fiber_table`, `witness_fiber_total_4`, `witness_Q_zero` · `[CI100]` 10 = `pred100_clause_count`, `caseI100_clause_count`, the 5 `caseI100_E_b1_r1_*` components + `_inhabited`, `a100_spec`, `b100_spec`, `c100_params_spec`.

### 5.3 Four measurement pitfalls found this wake (each one would have produced a false number)

* **PITFALL-1 (thm = 238 vs 237).** The unguarded pattern counts **`Round145RankUsedStrictIncrease.lean:271`**, which is a line of **prose inside a `/-- … -/` docstring** beginning "theorem `r145_blank_prefix_reaches` proves only `k ≤ 8`; …". The true declaration count in that file is **19**, which equals its 19 `#print axioms` rows and its summary's own `19/19`. So the seven-module theorem Σ is **237**; a naive grep reports 238 and would have manufactured a "theorem without a print" defect that does not exist. **Rule: an `=`-anchored regex over Lean source over-counts prose; cross-check `thm = prints` before believing either.**
* **PITFALL-2 (`sorry = 1` vs 0).** `grep -c 'sorryAx'` returns **1** across the seven logs — `BP149VoltageBinomialTotal.lean.log:39`, the lane's own gate block line `  sorryAx: 0`. It is a **self-report about the absence** of the token, not an axiom row. No `#print axioms` row in any of the seven logs carries `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler` (verified by `grep … | grep -vE '^\s*[0-9]+:\s+(sorryAx|Lean\.ofReduceBool|trustCompiler): 0$'`, which returns nothing outside the 22 `choice` rows).
* **PITFALL-3 (`def:Prop = 1` vs 0 for `[A306]`).** The arity-aware pattern matches **`A306RefuteCutFreeCountingObligation.lean:11`**, a docstring line that quotes `A296`'s declaration with its original indentation. `[A306]` declares **zero** `def : Prop`. Had I reported "1 bare obligation" for the module that *discharges* the obligation it quotes, the count would have been exactly backwards. Real declarations in the seven modules: **6** (1 parameterised, 5 bare, 0 fake) — §0.1.
* **PITFALL-4 (a live-round count is time-stamped).** `[GATE35]`'s round-34 aggregate is **`all_pass=0 … rejected=7`** in the round-34 record (`research/CAMPAIGN_STATE.md:6661`) and **`all_pass=7`** in round 35's archived run (`gate_round35.lead-all-round34.log:173`). These do not contradict: `:6661` states its own timestamp — "no round-34 log exists yet". A reader pairing the two numbers without the timestamps would report a phantom regression; round 35 already learned this for `LOG_PRESENT`/`MISSING_LOG` (`research/CAMPAIGN_STATE.md:6956`) and it recurs here.

### 5.4 Cells that are **转述**, not 实测 — kept separate on purpose

| cell | source | why not re-measured |
| :--- | :--- | :--- |
| `[GATE35]` `SELFTEST_PASS=108/108`, `RECORDS_PER_CASE=1`, `ENCODES_ARTIFACT=0`, the two `AGGREGATE_7` lines, `WITNESS_ABSENT` | `research/gate-logs-2026-12-10-round35/gate_round35.lead-*.log` | I read the logs but **executed nothing**; a tool verdict is not a mathematical claim either way |
| `[F9C35]` `SELFTEST_PASS=72/72`, the 91/89/2 pair counts, the control numerals `394 / 802,184 / 394 / 762,784 / 1296 / 1784` | `research/F9_ROUND35.md`, `fam_census_round35.all.log` | **no census script executed**; the *digest* I did verify (`fdcb43ad…`, three files) |
| "every archived log `diff`-clean against the Lead's own compiles" | `research/CAMPAIGN_STATE.md:7143` | requires compiles; **not** verified by this lane |
| the release body's "Post-publication sharpening" text | `research/CAMPAIGN_STATE.md:7119` | network artifact; what I *could* verify — that the tag's `A306` is byte-identical — I did (§0.4) |
| artifact Σ `7,351 / 451 / 201` (13 modules) | `research/CAMPAIGN_STATE.md:7076` | out of this lane's row set; **not** re-measured, and **not** used anywhere above |

### 5.5 The Σ I report, and its relation to the round-35 closeout

**Round 35: 3,850 lines · 237 theorems · 140 zero-axiom rows · 97 axiom-bearing rows · 22 `Classical.choice` rows · 6 real `def:Prop` (5 bare, 0 fake).**

**Against the round-35 close** (`research/CAMPAIGN_STATE.md:7131`–`:7143`): **完全一致 — 无差异.** Its per-module cells `269/753/195/395/911/351/976` lines, `8/43/7/19/99/19/42` printed, `1/14/3/12/95/5/10` zero-axiom, `22` choice, and its seven md5 prefixes all reproduce from the bytes this wake. Its closeout sentence is moreover **legal under the rule round 35 adopted**, because no input cell is `—` — which is precisely what could not be said of the round-34 cell that produced E1. The two cells the closeout does not state module-by-module are supplied here for the first time: **`[p]`-only rows = 17**, and **`def:Prop` = 6/5/0**.

**Predecessor, for the record and not for substitution:** round 34 is `3,852 / 233 / 66 / 0 / 7 arity-aware` (`[D7]` §8.2, re-measured then); round 35 differs in every column — one fewer line, four more theorems, **+74 zero-axiom rows**, `+22` choice, and one fewer `def:Prop`. The **22 choice rows are new** and are the round's one axiom-profile regression: round 34 had zero in all seven modules. They are all in `[CI100]`, all from `omega` over `Int`, all disclosed (`research/CAMPAIGN_STATE.md:7143`), and none is `Classical.choice` used to *construct* anything — but the honest statement is "the campaign's `choice`-free streak on gated modules ended in round 35 at one module", not "choice is unaffected".

---

## 6. UNVERIFIED (what round 35 did **not** settle)

* **Families 16, 17, 18, 19, 20 are all unproved.** `[CI99]` gives a *candidate* `q = 9` table (not BFS-cross-checked); `[CI100]` gives a *prefix* of family 20 with three open assembly `def : Prop`s (`:859`, `:870`, `:881`). `FAM19_TMIN = 5` (full table) is an **EXTRAPOLATION** (`F9_ROUND35.md:78`); its band-1 value `3` is a MEASUREMENT. **No row of this document licenses "family 19" or "family 20".**
* **The `L = 1` refutation is `[E]`, not `[K]`** (§3.2): `A308` is round-36 P1. Until it lands, the published "twice refuted" sentence has one kernel half and one arithmetic half.
* **`r139_unicyclic_revisit_le_one_open`** (`scratch-codex/persist-c/Round139RankOneRungNine.lean:757`) is still bare; `[R145]` is adjacent (monotonicity, strict-increase) and does not touch it. Round-36 P6 is the first lane aimed at it.
* **`S87.survivorComplete 24 12`, `s93_no_consistent_word_24`, `¬ ConsistentWord 24 w`**, and the `2^24` enumeration: untouched by round 35; `[S113]`'s scope marker names the first two and disclaims them.
* **`Round145`'s ladder ceiling `k ≤ 8`** (`:261`) is self-imposed, not an obstruction — the same file proves ranks 9 and 10 (`:281`, `:286`), so a `∀ k ≤ 10` is unwritten rather than blocked (`research/CAMPAIGN_STATE.md:7009`; round-36 P2).
* **Two counting numerals are asserted rather than measured**: `ci99_t4_empty_count : Nat := 2` (`:680`) and `ci99_empty_clauses := clause_count − t45_count` (`:673`, hence `= 0` at `:675`); and — **new this wake** — `caseI100_clause_count` (`:330`) is the same statement as `pred100_clause_count` (`:321`), so it does not measure the twelve class lemmas its docstring names (§2 L7). Round-36 has no lane for the third of these; it belongs in the round-37 micro list.
* **Daytona**: twelfth consecutive zero-new-data round (`research/CAMPAIGN_STATE.md:7190`); not cited as a result anywhere above.
* **The three column-3 mechanisms of §4 are rules, not proofs**: E1's rule is only as good as the next closeout's discipline, and E4's correction is only as good as the mutable release body, because the tag cannot be edited (§3.3).

---

## 7. Round 36 — ten lanes, **IN-FLIGHT**, not results

**IN-FLIGHT. Nothing in this section is a result, and nothing in §8 depends on it.** Measured at the snapshot: `research/gate-logs-2026-12-10-round36/` contains **one** file, `README.md` (2,283 B, `14:51`), and **zero** `.lean.log`; the round-36 dispatch is `research/CAMPAIGN_STATE.md:7160`–`:7193`, tally `0/10 gated` (`:7193`). The archive was created **three minutes after** dispatch, a recorded deviation from rounds 30–35 (`research/gate-logs-2026-12-10-round36/README.md`).

| lane | model | owned deliverable | target, in one line |
| :-: | :--- | :--- | :--- |
| P1 | v4-pro | `persist-a-width/A308CutFreeLOneMinimalRefutation.lean` | the `L = 1` refutation as kernel (`|cutFree 5 1| = 2`), `¬ obligation` **without** passing through `A306`'s closed form |
| P2 | v4-pro | `persist-c/Round146RankUsedPrefixLadder.lean` | lift `[R145]`'s self-imposed `k ≤ 8` ceiling, measure first to `N = 120` |
| P3 | v4-pro | `persist-a-width/A309CutFreeEightObstruction.lean` | does the `2^(L−8)` doubling law survive `n = 8`, or where does it first break |
| P4 | v4-pro | `persist-bprime/BP150VoltageHalfMassIdentity.lean` | the half-mass identity `Σ_{p≤m} C(2m,p) = 2^(2m−1) + C(2m,m)/2` |
| P5 | v4-pro | `persist-d/CaseI101Family19Band23KernelSweep.lean` | kernel sweep of bands 2/3 at `t = 5`, i.e. the two clauses `[CI99]`:684/:694 |
| P6 | v4-pro | `persist-c/Round147UnicyclicRankOneWindow.lean` | `Round139`'s residual corridor to `N = 12`: refute with a witness or widen |
| P7 | v4-pro | `persist-d/CaseI102Family18Band1Assembly.lean` | first real assembly attempt: family 18's 12 class lemmas into a band-1 invariant |
| F8 | flash | `scripts/gate_round36.py` + `research/GATE_TOOL_ROUND36.md` | **structural** witness detection replacing the name regex (`[GATE35]`:1540–`:1542`) + `SIGMA_INPUT_UNMEASURED` guard |
| F9 | flash | `scripts/fam_census_round36.py` + `research/F9_ROUND36.md` | parse `[CI99]`'s 88 clauses, test bands 2/3 with a **non-clause** engine, third `|cutFree 8 L|` table |
| F10 | flash | `research/PREPRINT_V11_DELTA_V8.md` | **this file** |

---

## 8. One licensed sentence

The following is the **only** sentence in this document offered as an externally quotable conclusion. Everything in §2 is conditional on its stated hypotheses and on the reader accepting the kernel; nothing in §7 is included.

> For the uniform block transport at `n = 5`, `¬ a296_cutFreeCountingObligation` is now a **kernel theorem** (`A306`), proved by an explicit `Nat`-level witness `L = max (8) (2b)` against the exact tail closed form `|cutFree 5 L| = 172·2^(L−8)`, so every rational rate `C = a/b < 2` fails while `C = 2` provably does not, the sharp density constant being `43/64`; the eight-bit window on which that closed form rests is proved **minimal** (`A307`: eight bits suffice for every word of every length, seven bits fail at an explicit pair of length-8 words, in both directions of the disagreement) — **and the refutation is not minimal**: because `|cutFree 5 1| = 2`, the same obligation is already false at `(n, L) = (5, 1)` by pure instantiation, an argument that uses no closed form, no census and no tail, so `A306` licenses the **tail-only, asymptotic** refutation (the statement that survives restricting to `L ≥ 8`, and the only version in which `43/64` is a threshold at all) while the `L = 1` argument licenses only that the obligation is false; alongside this, round 35 also made rank-used strict increase an **equivalence** for every state with `blank`'s first-hit ladder kernel at `27→28`, `29→30`, `37→38`, closed round 31's micro-gap by proving the layer table is a function of `(P mod 4, c mod 2)` with `P`-period exactly 4 and `c`-period exactly 2, exhibited a **candidate** family-19 `q = 9` table of 88 clauses whose `min_t = 5` is forced by two bands-2/3 clauses and not by band 1, opened **family 20's correct parameter block** `c = 12 / q = 10 / (12t−1, 11t−1)`, and booked the retired port quantity as exactly binomial with `Σ_p C(N,p) = 2^N` — none of which proves any family of Case I, closes any front in the family sense, produces the `q = 9` table's completeness, or turns the `L = 1` refutation into a theorem.

Every clause is one of the ten rows above; **no clause is `[E]` except the `L = 1` count, which is marked as such in the sentence itself**; it makes **no** priority claim; and it asserts **no** closure of any family, obligation or `def : Prop`. In particular it does **not** say that `A306` is the shortest refutation (§3.2 — it is not), that the `L = 1` refutation is kernel (§7 L1 — it is census plus kernel ingredients), that `n ≠ 5` has a closed form or a minimal window (§2 L1, L2), that families 18/19/20 are proved (§6), that `FAM19_TMIN = 5` for the full table is a measurement (§6 — it is an extrapolation), that `caseI100_clause_count` measures twelve lemmas (§2 L7 — it is a duplicate statement), or that the published artifact's headline phrasing was corrected in the artifact (§3.3 — it cannot be).

---

<!-- self-measure. A file cannot contain its own digest, so: `wc -l` and `wc -c` cover this WHOLE file, and the md5 covers this file MINUS these three comment lines (`head -n -3`). The three fields are left-padded to fixed width (4 / 6 / 32), so filling them in moves no byte and the two counts stay true:
     wc -l =  391   wc -c =  65684   md5sum(head -n -3) = 9aa92856f6b02696fab24321da167976 -->
