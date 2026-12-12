# Preprint v11 — Appendix R, delta 5: round 32 absorbed

**Lane:** F10, round 33 (paper / delta). **Owned file:** this one, created. No other file touched, renamed, edited or run. **Snapshot:** `2026-12-10 11:52 +08:00`, `release/v0.1-2026-12-08`,
HEAD `01d3b44`. **Predecessor:** `research/PREPRINT_V11_DELTA_V4.md` (393 lines, md5 `b9551bf6`).

**What this is.** Ten round-32 rows — **seven gated `.lean` modules**, **two tools**, **one paper artifact** — each with a quartet: what it **proves in the kernel**, what it **licenses**,
what it **does not license**, its **axiom profile**. Round 32 is the round in which Front A's `43/64` plateau stopped being a measurement and became a **theorem for every `L ≥ 8`**, and the
round in which round-31's own obligation `caseI95_step_open` was found **false as literally stated** — not unproved, false. Both are carried at full strength (§3): one upgrades a measurement
to a law, the other demotes a declared obligation to a refutation.

**What it is not.** Not a release; no front is closed; no `def : Prop` is proved; no family of Case I is proved — families 18 **and** 19 are **prefixes**, marked so wherever they appear.
**No `.lean` was compiled, built, edited or run for this document; no `lake build`; no `SingleBlackEarly`/ `SingleBlackFull`; no gate tool and no census script executed.** Verbs used:
`md5sum`, `wc -l`, `wc -c`, `stat -c`, `grep`, `sed`/`awk` for line addressing, `ls`, `find`, two `python3` pipe counts.

---

## 0. Reading guide

### 0.1 Scope tags (unchanged since delta 1 §0.1)

`[K]` kernel theorem · `[K0]` kernel, axiom-free · `[KD]` kernel whose content is a finite `decide` · `[O]` open `def … : Prop` · `[E]` external computation, outside the kernel · `[?]`
self-reported with no archived log · `[N]` no artifact. **`def : Prop` is never a theorem**, counted by the arity-aware pattern `^\s*(noncomputable )?def +\w+.*: *Prop` (delta 2 §0.1). Round
32 has **six**: one scope note (`a300_three_points_scope`), four obligations (`r142_asymptotic_open`, `caseI96_step_open`, `caseI96_no_drift_open`, `caseI96_q9_full_linear_excess_open`), one
parameterised predicate (`a300_MatchAtUniform`). `private` declarations: **0** in all seven modules.

### 0.2 Citation key and the Σ spine

| key | module | md5 (12) | lines | bytes | thm | prints | `def:Prop` | `[]` | `choice` |
| :--- | :--- | :--- | ---: | ---: | ---: | :-: | :-: | :-: | :-: |
| `[S108]` | `persist-b/S108CandidateGeomAllResidues` | `4e63de694f13` | 286 | 12,843 | 14 | 14 | 0 | 2 | 0 |
| `[S109]` | `persist-b/S109LayerTablePeriodicityUnderShift` | `44045a155677` | 252 | 11,941 | 15 | 15 | 0 | 4 | 0 |
| `[A300]` | `persist-a-width/A300CutFreeEightTenCriterion` | `5493dad4d44a` | 373 | 17,689 | 19 | **25** | **2** | 7 | 0 |
| `[A301]` | `persist-a-width/A301CutFreeLowerBoundSharp` | `72c081e6e42d` | 441 | 19,869 | 27 | 27 | 0 | 2 | 0 |
| `[BP146]` | `persist-bprime/BP146PortVoltageExtremalStructure` | `486837fd396e` | **248** | 10,880 | 11 | 11 | 0 | 3 | 0 |
| `[R142]` | `persist-c/Round142RankUsedUnboundedProof` | `9412f70ba712` | 371 | 16,872 | 17 | 17 | 1 | 10 | 0 |
| `[CI96]` | `persist-d/CaseI96Family18Assembly` | `700d4c0b5d7f` | 981 | 54,225 | 41 | 41 | 3 | 9 | **18** |
| **Σ** | — | — | **2,952** | **144,319** | **144** | **150** | **6** | **37** | **18** |

Mine, per delta 3 §3(d): `lines`/`bytes` = `wc -l`/`stat -c%s`, `md5` = `md5sum`, `thm` = `grep -cE '^(private |protected )?(theorem|lemma) '`, `prints` = `grep -c '^#print axioms'` over the
**source**, `[]`/`choice` = `grep -c` over each module's compile log. `thm ≠ prints` in one row only: `[A300]` additionally prints six non-theorem `def`s (`a300_evOdRow`,
`a300_MatchAtUniform`, `a300_uniformMatchedDec`, `a300_cutFreeBelow5Dec`, `a300_k4_counterexample`, `a300_three_points_scope`), so `19 + 6 = 25`. Every md5 equals its `.summary`'s.

**Axiom sets as printed** — recounted from logs, never quoted from a lane table:

| key | `[]` | `[propext]` | `[propext, Quot.sound]` | `+ Classical.choice` | Σ |
| :--- | :-: | :-: | :-: | :-: | :-: |
| `[S108]` | 2 | 4 | 8 | 0 | 14 |
| `[S109]` | 4 | 1 | 10 | 0 | 15 |
| `[A300]` | 7 | 7 | 11 | 0 | 25 |
| `[A301]` | 2 | 13 | 12 | 0 | 27 |
| `[BP146]` | 3 | 1 | 7 | 0 | 11 |
| `[R142]` | 10 | 0 | 7 | 0 | 17 |
| `[CI96]` | 9 | 3 | 11 | **18** | 41 |
| **Σ** | **37** | **29** | **66** | **18** | **150** |

No round-32 module declares an axiom (`grep -c '^axiom '` = 0 in all seven); none uses `native_decide` outside header prose; none uses `Lean.ofReduceBool`. The only `Classical.choice` is
Lean core's, via `omega` over `Int` (`[CI96]`, 18 rows — the same 18/35 pattern as `[CI95]`).

### 0.3 The archive: round 32 has **no gate-log directory**, and its logs live in `/tmp`

`ls -d research/gate-logs-2026-12-10-round*` gives `round28/29/30/31` — **no `round32`**. The seven round-32 `lean` logs exist only in `/tmp` (`s108_gate.log`, `s109_gate.log`,
`a300_gate.log`, `a301_gate2.log`, `bp146_gate_final.log`, `r142_compile2.log`, `CaseI96_compile.log`) and matched the Lead's table row for row when I recounted them this wake. They are
**recountable but not durable**: a `/tmp` sweep destroys the only byte-level witness for 150 `#print axioms` rows. Round 33's F8 lane was commissioned to add `--archive-check` with expected
`MISSING_LOG=7` — a tool that fails loudly beats an archive made to look complete, and the cost is that every `[]` and `choice` cell above comes from a log **not in the repository**. One
delta-4 defect **was closed** during round 32: `[R139]`'s missing log was re-created and is recounted in §6.4, retiring delta 4's `†`.

### 0.4 The two tools and the one paper artifact

| key | path | md5 (12) | lines | bytes | tier |
| :--- | :--- | :--- | ---: | ---: | :--- |
| `[GATE32]` | `scripts/gate_round32.py` | `ab54e092a546` | 1,696 | 74,647 | tool |
| `[GATE32DOC]` | `research/GATE_TOOL_ROUND32.md` | `3930841b7120` | 290 | 14,850 | tool report |
| `[F9C32]` | `scripts/fam_census_round32.py` | `40a68ec2dd36` | 857 | 31,720 | `[E]` |
| `[F9-32]` | `research/F9_ROUND32.md` | `aeb840375b7c` | 289 | 11,800 | `[E]` |
| `[D4]` | `research/PREPRINT_V11_DELTA_V4.md` | `b9551bf6928b` | 393 | 45,206 | paper |

`[GATE32]`'s manifest is the **round-31** archive. `--all` prints `1 PASS + 7 PASS_PARTIAL`, `GATE_VERDICT=PARTIAL_PRESENT`, `REAL_EXIT=1` — a **conservative PARTIAL, not a failure** (§1
L2).

---

## 1. LEAD-PROSE-CORRECTIONS (round 32)

Six rows where round-32 prose and the bytes disagree. The bytes win. **F10-5** marks rows found here.

| # | 原句 (as written) | 错在哪 | 更正 | 谁发现 |
| :-: | :--- | :--- | :--- | :--- |
| L1 | closeout table: `BP146…` is **287 lines** | `wc -l` = **248**; file ends in `\n` (`od -c`). 287 is **`BP145`'s** count from delta 4 §0.2 — the row was copied, not measured | module is **248 lines / 10,880 B**; `287` must not reappear. **COUNT DISAGREEMENT #1** (§6.2) | **F10-5** |
| L2 | `[GATE32] --all` → `PARTIAL_PRESENT`, `REAL_EXIT=1`, readable as round 31 failing | the 7 `PASS_PARTIAL` rows are the tool's **two conservative axes**: (i) parameterised `def:Prop` flags `a298_MatchAtUniform`, a *predicate definition with a `Decidable` instance*, used as a hypothesis; (ii) `WITNESS_ABSENT`×5 means no axiom row's **name** matches `witness\|inhabited\|nonvacuous`, while A299/S107/CaseI95/Round139/A298 prove inhabitedness via structural lemmas named only by content | read `PARTIAL_PRESENT` as *"the record's naming is incomplete"*, never *"the theorem is unproved"*. Delta 3 §3(e) generalised: **the tool audits the record, never the mathematics** | Lead; restated **F10-5** |
| L3 | record: CaseI96 has "**9 axiom-free rows** (the `caseI96_*_witness_*` lemmas are zero-axiom)" | the gloss misleads: of the 9, **5** are the `…_witness_{…}` + `_inhabited` bundle, **2** are the clause counts, **2** are `a96_spec`/`b96_spec`, which are `rfl` | quote the **count** (9), not the gloss; `_spec` carries no mathematical content, as `[CI95]`'s `a95_spec`/`b95_spec` did not | recount **F10-5** |
| L4 | `[A300]` `.summary`: "`def:Prop=1`" | the campaign's **own** pattern (§0.1) matches **two**: `a300_three_points_scope : Prop` **and** `def a300_MatchAtUniform (k : Nat) (p : Row) : Prop`. The lane counted the bare one only | report **2** and name both, as delta 4 did for `a298_MatchAtUniform`. **COUNT DISAGREEMENT #2** — spec/intent divergence, same class as L2 | **F10-5** |
| L5 | `[BP146]` witness docstrings: "(TIER: **EVIDENCE**)" (3×) | these are `decide`-closed numeral facts **inside** the kernel (`bp143_Q (fun _ => true) 4 = -4`); every other docstring in the file says `TIER: KERNEL` | tier is **`[K0]`** (axiom-free, log-confirmed); "EVIDENCE" there is a typo and must not demote the witnesses | **F10-5** |
| L6 | record: `[A300]` completion prose said "printed=15/15" | the source has **25** `^#print axioms` lines and the lane's own `.summary` says `25 (19 theorems + 6 defs)` | gate at **25/25**; the file is correct. Recorded because a lane *message* and a lane *summary* disagreed and only the **source** settled it | Lead; **F10-5** |

---

## 2. The round-32 delta: ten rows, ten quartets

Rows L1–L7 are the seven gated modules, L8–L9 the tools, L10 the paper artifact. Verbatim signatures in §2.1 so every cell is checkable.

### P1 `[S108]` — `S108CandidateGeomAllResidues` (286 ls · `4e63de694f13`)

**PROVED (kernel).** `s108_candidateGeom_popcount_parity` (`:130`): for **all** `P w`, `candidateGeom P w = true` forces `(P % 4 = 0 ∧ cnt even) ∨ (P % 4 = 2 ∧ cnt odd)`; residues `1`/`3`
contribute nothing because they are impossible, so the disjunction is **complete**. `s108_no_odd_P_candidateGeom` (`:165`): `P % 2 = 1 → candidateGeom = false` — `P` even is **proved** from
the heading normal form, not assumed. `s108_heading_north_iff_layerTable` (`:113`): heading `.north` ⇔ `layerTable P (countTrue w P) = .north` (the explicit `S107` consumption). Residue
arithmetic `s108_mod4_zero_forces_even` / `_P` / `s108_residue2_forces_odd` (`:84`,`:94`,`:102`), all `omega`. `s108_parity_table` (`:201`, `decide +kernel`) and `s108_parityTable_mem`
(`:208`, `simp` over an `omega` split) give `(0,0),(1,2),(2,1),(3,2)` — `0`=even, `1`=odd, `2`=impossible — by **two** paths. `[K0]` witnesses on both live classes: `(24, maskWord 0x2842)`
(count 4) and `(26, maskWord 1)` (count 1).

**LICENSES** — conditional: popcount parity is **determined by `P mod 4` for every `P`**, in **one** theorem rather than two residue-conditional ones; both live classes are inhabited, so the
law is not vacuous; `S106`'s residue-2 bridge is **re-derivable from `S100` alone** (done here, `S106`'s `.olean` absent).

**DOES NOT LICENSE** — **sufficiency**: "odd popcount ⇒ `candidateGeom`" is not proved here, was a bare `Prop` (`s106_open`) in round 31, and `[S103]` already exhibits an even-count word
failing on drift. Nor drift/phase (positional, `s100_prunePrefix_congr_positional`). Nor any sub-exponential reduction of the `2^P` enumeration: the law removes **one factor** (all words for
odd `P`, half for even `P`), never the exponent. Nor `S87.survivorComplete 24` or `¬ ConsistentWord 24 w`. Nor "residues 1/3 are empty *by census*" — they are empty because the heading
equation has no solution there, a far cheaper fact.

**AXIOM PROFILE** — `[]` **2** (`s108_parity_table`, `s108_eval_26_mod4`) · `[propext]` **4** · `[propext, Quot.sound]` **8** · choice **0** · custom axiom **0** · `sorryAx` **0**.

### P2 `[S109]` — `S109LayerTablePeriodicityUnderShift` (252 ls · `44045a155677`)

**PROVED (kernel).** `s109_layer_shift` (`:101`): `layerTable P (c+d) = layerTable (P + 2c) d`, with the mod-4 identity (`:88`), commuted forms (`:94`,`:108`) and the `dirOf` spelling
(`:117`). `s109_count_additive` (`:129`): `countTrue w (m+n) = countTrue w m + countTrue (fun i => w (m+i)) n` — the **true** split law read from `s100_countTrue`'s real definition (a prefix
`countP`, *not* a `List.take`/`drop` construction, which would not typecheck); `s109_layer_count_additive` (`:143`) is the `P`-offset form. `s109_layerTable_8row_complete` (`:183`) +
`_length` (`:158`, `=8`) + `_crosscheck` (`:163`, `decide +kernel`) + `_residue_row_mem` (`:170`). `s109_layerTable_not_period2_P` (`:203`): period **2** in `P` excluded — the only new
minimality bit; `s109_period_lcm` (`:217`) bundles all six conjuncts including `Nat.lcm 4 2 = 4`.

**LICENSES** — conditional: the layer table is **additive and commutative in the shift**; the heading prefix count splits additively at any split point; the period pair is `(4,2)` with
**both minimalities witnessed**, so "`P`-period 2 suffices" is refuted in the kernel.

**DOES NOT LICENSE** — **any count, parity or density law**: bookkeeping on a `Direction`-valued table plus a prefix sum says nothing about how many words pass anything. Nor "`2c` is inert"
(the `c`-period is 2 and *minimal*). Nor any drift/phase consequence, nor `S87.survivorComplete 24`. The header's own assessment — "elementary arithmetic … introduces no new structural
mathematics" — is correct and fixes the row's weight.

**AXIOM PROFILE** — `[]` **4** (`_8row_length`, `_8row_crosscheck`, `_not_period2_P`, `lcm_4_2`) · `[propext]` **1** (`_rows_inhabited`) · `[propext, Quot.sound]` **10** · choice **0**.

### P3 `[A300]` — `A300CutFreeEightTenCriterion` (373 ls · `5493dad4d44a`)

**PROVED (kernel).** The uniform-match criterion re-derived locally (`A298`'s `.olean` absent): `a300_matchAt_uniform_iff` — `MatchAt k (p,p,p,p) ↔ ev.length = k ∧ od.length = k ∧ cnt ev =
cnt od ∧ cnt ev + cnt od = k` — plus `a300_matchAt_uniform_odd_impossible`, so `CutFreeBelow 5` collapses to **exactly** "no match at `k=2` ∧ no match at `k=4`"
(`a300_cutFreeBelow_five_iff`). The three counts via the **criterion predicate** `a300_cutFreeBelow5Dec`, a path distinct from `A297`'s direct enumeration: `48` (`:243`), `172` (`:258`),
`688` (`:304`, chunked as four 256-word blocks of `172`; a single 1024-word `decide` OOMs, as `A296` measured), bundled at `:325`. **`k = 4` is LIVE at `L = 8`** — `[K0]`
`a300_k4_live_at_eight` (`:220`): `00001111` passes the `k=2` xor exclusion (`b0 = b2`, `b1 = b3`) and **fails** `k=4` (each half carries two blacks), so it is excluded
(`a300_k4_counterexample_omitted`, `:227`). This one word is *why* `172 < 3/4 · 256 = 192`.

**LICENSES** — conditional: `48/172/688` have a **structural** explanation under the fixed `a296_toBlock` transport; the width-4 condition is **not vacuous from `L = 8`**, with a kernel
witness pair; `a300_L8_criterion_sandwich` pins `172` by a second path.

**DOES NOT LICENSE** — **any `∀` law**: three points, and `a300_three_points_scope` says so; no `∀ even L` density law, no `43/64` plateau, no `C < 2`. (Round 32's `L ≥ 8` law lives in
`[A301]` — do **not** move A301's licence onto A300's md5.) Nor "independent of `A297`" in the strong sense: the algebra is re-derived but all three values are `decide` leaves over the same
word lists. Nor "the second path is axiom-free": of 7 zero rows only **2** are theorems; the other 5 are data `def`s.

**AXIOM PROFILE** — `[]` **7** (2 theorems + 5 non-theorem `def`s) · `[propext]` **7** · `[propext, Quot.sound]` **11** · choice **0**.

### P4 `[A301]` — `A301CutFreeLowerBoundSharp` (441 ls · `72c081e6e42d`)

**PROVED (kernel).** **The `L ≥ 8` law.** `a301_cutFreeBelowDec_push` (`:260`): for `L ≥ 8`, appending a bit does not change the cut-free-below-5 decision, because it depends only on the
first 8 bits; hence `a301_cutFreeList_length_double` (`:294`) `|cutFree (L+1)| = 2·|cutFree L|` for `L ≥ 8`; hence **`a301_cutFree_count_general` (`:305`)** `|cutFree L| = 172·2^(L−8) =
43·2^(L−6)` for every `L ≥ 8`. **The matching lower bound** `a301_cutFree_lower_bound` (`:326`): `2^(L−1) ≤ |cutFree L|` for every `L ≥ 4`, in two regimes — `4 ≤ L ≤ 7` by per-`L` `decide`
(`= 2^L − 2^(L−2)`), `L ≥ 8` by the law with `43 ≥ 32`; the arithmetic `2^(L−1) = 128·2^(L−8)` and `128 ≤ 172` is written out, not assumed. The two-xor quarter re-derived (`A299`'s `.olean`
absent): `a301_k2_count_closed_form` (`:181`) `= 2^(L−2)` for `L ≥ 4`, plus a fresh `decide` at `L = 8` (`= 64`). Sharp points `32/128/512 ≤ …` at `L = 6/8/10`; `a301_L6_unique_tight`
(`:367`) — `48·4 = 3·2^6` **and** `172·4 < 3·2^8`, uniqueness claimed **only over `{6,8}`**; the exact sandwich `172 ≤
|cutFree 8| ≤ 172`. `[K0]` witnesses at `L = 6`: all-`false` is cut-free; `110000` is not (matched width-2 prefix).

**LICENSES** — conditional: `43/64` is a **law for every `L ≥ 8`**; the census **doubles exactly** from `L = 8`; the uniform-transport density is **pinched** to `[1/2, 3/4]` for all `L ≥ 4`
and **exactly `43/64`** for all `L ≥ 8`; the commissioned `2^L ≤ 4·|cutFree L|` (density `≥ 1/4`) is true but **weak**, so the honest headline is `2^(L−1) ≤ |cutFree L|`.

**DOES NOT LICENSE** — **any `C < 2` conclusion**: the uniform transport has rate exactly `2`, and a `C < 2` law needs a **different, richer** word→block map, untouched and unrefuted. Nor
any trajectory/ant assertion. Nor "`L = 6` is the unique tight point of all `L`" — the theorem says `{6,8}`; `L = 4,5,7` also attain `3/4` per `[E]` (§5.2). Nor "the `L = 8` base is proved
here": it is imported from `A297.a297_cutFree_count_L8`, a `decide` over 256 words, so the law is "`A297`'s one measured point plus doubling" and depends on that leaf.

**AXIOM PROFILE** — `[]` **2** (`a301_toList_length`, `a301_toBlock_eq`) · `[propext]` **13** · `[propext, Quot.sound]` **12** · choice **0**. **Quote only with its gate history:** the 11:04
bytes **failed** (`EXIT=1`, 3 errors at `:195`/`:323`/`:371`, `a301_L6_unique_tight` **depending on `sorryAx`**). Only md5 `72c081e6e42d` is a theorem.

### P5 `[BP146]` — `BP146PortVoltageExtremalStructure` (**248** ls · `486837fd396e`)

**PROVED (kernel).** `bp146_Q_extremal_iff` (`:81`): `Q = N ↔ popcount = 0` **and** `Q = −N ↔ popcount = N`, **both directions**, re-derived from `bp144_Q_eq_popcount` on this file's own
proof tree rather than re-exported. `bp146_Q_parity` (`:117`) `Q ≡ N (mod 2)`; `bp146_Q_natAbs_parity` (`:126`) `|Q| ≡ N (mod 2)`; `bp146_Q_abs_le` (`:149`) `|Q| ≤ N` — `BP145`'s span bound
re-derived (`BP145` has no `.olean`) — bundled as `bp146_Q_achievement_set` (`:172`), the **congruence** characterisation of `{−N, −N+2, …, N−2, N}` (not a set enumeration).
`bp146_Q_zero_iff` (`:183`): `Q = 0 ↔ 2·popcount = N`. `bp146_Q_monotone_fibers` (`:200`): the fibers of `Q` **are** popcount's. `[K0]` witnesses `Q = 0` at `N = 2`, `Q = N = 4`, `Q = −N =
−4`.

**LICENSES** — conditional: `bp143_Q` carries **exactly and only** popcount's information, and Front B′'s retirement is now **quantitative on the extremal side** — extrema characterised both
ways, achievable set an arithmetic progression with a congruence criterion, zero locus "exactly half black", fiber partition collapsed onto popcount's.

**DOES NOT LICENSE** — **any revival of B′**: retired, and this file strengthens the retirement. Nor `o(N)`, `tailVoltageSlack`, midpoint or highway. Nor the one-step `±1` law — deliberately
**not** re-proved here (`BP145`'s job, delta 4 §2 L5). Nor "`Q` measures drift": `Q = N − 2p` re-encodes a prefix popcount and says nothing about position. Note §1 L5: "TIER: EVIDENCE"
appears 3× and is wrong.

**AXIOM PROFILE** — `[]` **3** (all three witnesses) · `[propext]` **1** (`bp146_popcount_le_N`) · `[propext, Quot.sound]` **7** · choice **0**.

### P6 `[R142]` — `Round142RankUsedUnboundedProof` (371 ls · `9412f70ba712`)

**PROVED (kernel).** The universal step law, re-derived (`Round141`'s `.olean` absent): `r142_monotone_step` (`:115`) `rUsedUpTo s (N+1) = rUsedUpTo s N ∨ = rUsedUpTo s N + 1` for **every**
state; `r142_nondecreasing` (`:128`) and the gap form (`:136`). Eight per-word two-point thresholds, **all `[K0]`**: `T4 = 15,16,23,16` and `T5 = 23,24,28,24` for `blank / singleBlack(0,0) /
twoBlack / twoBlackDiag`; `r142_blank_fifth_threshold` (`:181`) is blank's `rUsedUpTo 22 = 4 ∧ rUsedUpTo 23 = 5`. `r142_unbounded_step_law` (`:211`): the **honest** existential `∃ N, 5 ≤
rUsedUpTo blank N`, witnessed at `N = 23`; `r142_blank_at_least_five_from` (`:222`): persistence from `N ≥ 23`. `r142_step_law_not_step_by_two` (`:239`): `rUsedUpTo s (N+1) ≠ rUsedUpTo s N +
2` for all `s, N`, with `r142_step_by_one_witness` (`:250`, `[K0]`) inhabiting the `+1` case at `22 → 23`. `r142_threshold_gap` (`:267`, `[K0]`): `15 < 16 = 16 < 23`, gaps `1` and `7`.

**LICENSES** — conditional: `blank` reaches rank 5 **first at `N = 23`**; the step is **never `+2`** (the `∀`-form is refuted, not unproved); all four reference words have exact first-4 and
first-5 horizons pinned at two points each with **zero axioms**; `rUsedUpTo blank` never drops below 5 after `N = 23`.

**DOES NOT LICENSE** — **asymptotic unboundedness**: `∀ k, ∃ N, k ≤ rUsedUpTo blank N` is the bare `Prop` `r142_asymptotic_open` (`:285`), never asserted nor refuted, because a `0`/`+1`
sequence can reach 5 and plateau forever. Nor any threshold for a word outside the four. Nor the old false cap `∀ s N, rUsedUpTo s N ≤ 3` — `blank` leaves rank 3 at `N = 15`. Nor firstness
beyond the measured points (a two-line corollary of `r142_nondecreasing_general`, **unwritten**). Nor `[K]` status for the header's `N = 0..29` table — that is `[E]` probe output.

**AXIOM PROFILE** — `[]` **10** (eight threshold leaves + `r142_step_by_one_witness` + `r142_threshold_gap`) · `[propext]` **0** · `[propext, Quot.sound]` **7** · choice **0** — the round's
cleanest per-theorem profile.

### P7 `[CI96]` — `CaseI96Family18Assembly` (981 ls · `700d4c0b5d7f`)

**PROVED (kernel).** Family-19 parameters `a96 t = 11t−1`, `b96 t = 10t−1`, `m96 t = 2·((t−1)/2) − 2`, `cap96 t = 31t−3+m96 t`, band `k96` over four intervals, offset `o96` (`:97`–`:110`);
ladder `c = 11`, `q = 9`, `t ≥ 4`, `r = t−1`. The staircase potential `phi96` with `q = 9` (ten offset runs `j = 0..9`): `X = 10o−10m−1−b·j`, `c = −11o+11m−2+a·j`, plus `phi96_reduce`
(`:145`) and `k96_r0..r3` (`:155`–`:164`). Twenty potential/band bricks `X96_low`, `c96_low`, `X96_r1..r5`, `c96_r1..r5` (`:183`–`:259`), each by `omega` on `Int`, with
`m96_nonneg`/`m96_le`/`m96_even` (`:167`–`:177`) supplying the **parity trap** every class lemma keeps in context. **Twelve** single-step run-reduction lemmas `case96_{E,W,N,S}_b1_r{…}`
(`:345`–`:818`), each `phi96 t (succPQ …).1 = addPoint (phi96 t L) (u34 (turn c d))` under `4 ≤ t`, band `k = 1`, one offset range — the exact `CaseI95` shape. `pred96_clause_count` (`:329`,
`[K0]`) = 12 and `caseI96_clause_count` (`:338`) — **COUNTING, NOT completeness**, as the file states. `[K0]` non-vacuity bundle `caseI96_E_b1_r1_witness_{…}` + `_inhabited` at `(t,L,c) =
(4,43,false)`; `a96_spec`/`b96_spec` are `rfl`.

**LICENSES** — conditional: a **family-19 prefix** exists in the kernel — parameters, `q = 9` staircase potential with ten offset runs, twenty bricks, twelve class lemmas, a declared
12-clause prefix table — structurally identical to families 17/18, with an **inhabited** hypothesis bundle.

**DOES NOT LICENSE** — **family 19 is not proved**, and neither is family 18 (`族 19 未证明，禁止计入族账`); the content must not enter the family ledger. Nor "the reachable-state table is complete"
(`pred96_clause_count` counts declared clause **lists**). Nor "the three assembly obligations are discharged": `caseI96_step_open` (`:866`), `caseI96_no_drift_open` (`:877`),
`caseI96_q9_full_linear_excess_open` (`:888`) are bare `Prop`s, never asserted. Nor "a band-1 prefix can be extended one band at a time" — §3(a) shows that is **false** on family 18, and
family 19's band 1 `[10t−1, 20t−3]` has length `10t−2 <
|b96 t| = 10t−1`, the identical obstruction. Nor "41 independent theorems": `a96_spec`/`b96_spec` are `rfl`.

**AXIOM PROFILE** — `[]` **9** (5 witness rows + 2 clause counts + 2 `_spec` `rfl`s) · `[propext]` **3** · `[propext, Quot.sound]` **11** · **`Classical.choice` 18** (via `omega` over `Int`,
disclosed in file and record — the same 18/35 pattern as `[CI95]`) · custom axiom **0**. The 18 choice rows are not optional: `omega` over `Int` reaches `Classical.choice` through
linear-order decidability.

### F8 `[GATE32]` — `scripts/gate_round32.py` + `GATE_TOOL_ROUND32.md` (1,696 ls)

**PROVED (kernel).** None — a tool, no proof content.

**LICENSES** — because it was **run**, not read (`SELFTEST_POS=30/30`, `SELFTEST_NEG=30/30`, `SELFTEST_PASS=60/60`, `SELFTEST_FORMAT=PASS=60/DENOM=60`, `SELFTEST_ENCODES_ARTIFACT=0`,
`SELFTEST=OK`; `--fix-move` idempotent with `MOVE_ELIGIBLE=0` and a stable `DIR_DIGEST` across two runs; `INPUT_SNAPSHOT_MD5=d19743df087aa148…`): the round-31 archive can be **recounted** on
the axes it measures; the round-30 zero-axiom counting defect is **scored rather than hidden** (the defective `naive_count` is kept and printed beside the corrected count); round-31's
`S107`/`CaseI95`/`Round139` log gaps were **closed**.

**DOES NOT LICENSE** — **anything about round 32**: the manifest is the round-31 archive, so `1 PASS + 7 PASS_PARTIAL` is a statement about round **31** and a round-32 delta must not borrow
the tool's authority (§1 L2). Nor "`PASS` means the mathematics was verified" — it means *the log matches the source at this md5 with one axiom row per target and no `sorryAx`*. Nor
"`PARTIAL` means unproved" (§1 L2). Nor "the audit is complete": `WITNESS_ABSENT` was a **naming** test and five rows with genuinely inhabited content failed it.

**AXIOM PROFILE** — n/a (no `#print axioms` rows; the tool executes no Lean).

### F9 `[F9C32]` — `scripts/fam_census_round32.py` + `F9_ROUND32.md` (857 ls)

**PROVED (kernel).** None; self-declared `TIER: EVIDENCE … Nothing here enters the Lean trust base`.

**LICENSES** — because it was **run** (`30 PASS / 30 total`, positive `20/20`, negative controls `10/10`, two consecutive `--all` runs byte-identical): independent from-scratch reproduction
of `48/172/688` at `L = 6,8,10`; of the two-xor count `2^(L−2)` as `16,64,256,1024` at `L = 6,8,10,12`; of the four `Round141` thresholds `15,16,23,16` and `rUsedUpTo == qUsed` on `N =
0..24`; of `{t ∈ 4..200 : m95 t = 0} = {4}` and `{t ∈ ℤ} = {3,4}` (same for `m86`); of the fourth-path class checks (`N/b3/#18` empty at `t=4`, `L = 123` at `t=5`; `W/b2/#16` empty, `L =
79`). It demonstrates its own teeth: a reversed-`turn` mutant moves `twoBlack`'s threshold to `19`, so the check is live, not fitted.

**DOES NOT LICENSE** — **any of it as a theorem.** Nor "`m95 t = 0 ⟺ t = 4`" over all of `ℤ` — false, `m95 3 = 0` too, which is why every family lemma carries `4 ≤ t` and why that hypothesis
is **load-bearing**. Nor `FAM18_TMIN=5` as a family-18 result (a property of the *full* table; the twelve published `CaseI95` clauses are band-1 only). Also: the lane first printed
`SELFTEST_PASS=20/30` (`pos_pass` over `pos+neg`) — the **same** "number that looks like a failure rate inside a gate log" defect flagged in round 30; the Lead fixed the label (md5
`43dedf57…` → `40a68ec2…`). Cite the corrected md5 only.

**AXIOM PROFILE** — n/a.

### F10 `[D4]` — `PREPRINT_V11_DELTA_V4.md` (393 ls · `b9551bf6928b`)

**PROVED (kernel).** None — a paper artifact.

**LICENSES** — a *reading of round 31*, and only that: round-31's eight modules carry **171** `#print axioms` rows over **3,389** lines with **23** zero-axiom and **36** `choice` rows (the
Lead re-derived all four totals independently; they matched exactly); `43/64` was **not** a law at round 31; family 18 was a **prefix**; and round-31's `A299` lane-authored axiom table was
optimistic where its log was authoritative.

**DOES NOT LICENSE** — any round-32 fact: `[D4]` predates `A301`'s law, `[CI96]`, and the `caseI95_step_open` refutation, so a reader wanting round 32 must read §2. Nor any mathematical
claim on its own authority — its own §5 licenses exactly one sentence about round 31.

**AXIOM PROFILE** — n/a.

### 2.1 Verbatim signatures (so every cell above is checkable)

```
[S108] s108_candidateGeom_popcount_parity (P) (w) (h : candidateGeom P w = true) :
          (P % 4 = 0 ∧ countTrue w P % 2 = 0) ∨ (P % 4 = 2 ∧ countTrue w P % 2 = 1)   -- :130
        s108_no_odd_P_candidateGeom (P) (w) (hP : P % 2 = 1) : candidateGeom P w = false -- :165
        s108_heading_north_iff_layerTable (P) (w) :
          (wordTrace w P).2 = .north ↔ s107_layerTable P (countTrue w P) = .north      -- :113
[S109]  s109_layer_shift (P) (c) (d) : layerTable P (c + d) = layerTable (P + 2*c) d     -- :101
        s109_count_additive (w) (m) (n) :
          countTrue w (m+n) = countTrue w m + countTrue (fun i => w (m+i)) n           -- :129
        s109_layerTable_8row_complete (p) (c) :
          (p % 4, c % 2, layerTable p c) ∈ s109_layerTable_rows                        -- :183
[A300]  a300_k4_live_at_eight : ∃ w : Word 8,
          a300_uniformMatchedDec 2 w = false ∧ a300_uniformMatchedDec 4 w = true       -- :220
        a300_L6/L8/L10_criterion_count : 48 / 172 / 688                                -- :243,:258,:304
        def a300_three_points_scope : Prop := (…6)=48 ∧ (…8)=172 ∧ (…10)=688           -- :336, BARE
[A301]  a301_cutFreeBelowDec_push {L} (w) (b) (hL : 8 ≤ L) :
          a296_cutFreeBelowDec 5 (w.push b) = a296_cutFreeBelowDec 5 w                  -- :260
        a301_cutFreeList_length_double {L} (hL : 8 ≤ L) :
          (a296_cutFreeList 5 (L+1)).length = 2 * (a296_cutFreeList 5 L).length         -- :294
        a301_cutFree_count_general (L) (hL : 8 ≤ L) :
          (a296_cutFreeList 5 L).length = 172 * 2 ^ (L - 8)                             -- :305
        a301_cutFree_lower_bound (L) (hL : 4 ≤ L) :
          2 ^ (L - 1) ≤ (a296_cutFreeList 5 L).length                                   -- :326
        a301_L6_unique_tight : (…6)*4 = 3*2^6 ∧ (…8)*4 < 3*2^8                          -- :367
[BP146] bp146_Q_extremal_iff (w) (N) :
          (Q w N = N ↔ popcount w N = 0) ∧ (Q w N = -N ↔ popcount w N = N)              -- :81
        bp146_Q_achievement_set (w) (N) :
          (Q w N - N) % 2 = 0 ∧ (|Q w N| - N) % 2 = 0 ∧ |Q w N| ≤ N                     -- :172
        bp146_Q_monotone_fibers (w) (w') (N) :
          Q w N = Q w' N ↔ popcount w N = popcount w' N                                 -- :200
[R142]  r142_monotone_step (s) (N) : rUsedUpTo s (N+1) = rUsedUpTo s N
                                  ∨ rUsedUpTo s (N+1) = rUsedUpTo s N + 1               -- :115
        r142_blank_fifth_threshold : rUsedUpTo blank 22 = 4 ∧ rUsedUpTo blank 23 = 5    -- :181
        r142_unbounded_step_law : ∃ N, 5 ≤ rUsedUpTo blank N                            -- :211
        r142_step_law_not_step_by_two (s) (N) : rUsedUpTo s (N+1) ≠ rUsedUpTo s N + 2   -- :239
        def r142_asymptotic_open : Prop := ∀ k, ∃ N, k ≤ rUsedUpTo blank N              -- :285, BARE
[CI96]  def a96 t := 11*t-1  def b96 t := 10*t-1  def m96 t := 2*((t-1)/2)-2  cap96 t := 31*t-3+m96 t
        case96_E_b1_r1 {t L} {c} (ht : 4 ≤ t) (hk : k96 t L = 1) (h1) (h2) :
          phi96 t (succPQ (a96 t) (b96 t) (L, .east) c).1
            = addPoint (phi96 t L) (u34 (turn c .east))                                 -- :345
        pred96_clause_count : east + north + west + south counts = 12                   -- :329
        def caseI96_step_open / _no_drift_open / _q9_full_linear_excess_open            -- :866,:877,:888
```

---

## 3. The two negative results, at full strength

### 3(a) `caseI95_step_open` is **FALSE** as literally stated — families 18/19 stay unproved

`CaseI95EighteenthFamilyPrefix` (`:819`) declares `def caseI95_step_open : Prop := ∀ {t L} {d} {c}, 4 ≤ t → … → pred95 t L d → pred95 t (succPQ (a95 t) (b95 t) (L,d) c).1 (succPQ …).2 ∧
phi95 t (…).1 = addPoint …`. `pred95` is a **band-1-only** prefix table: all **twelve** clause lists assert `k95 t L = 1`. A legal level-walk step changes `L` by `±b = ±(9t−1)` (east/west)
or `±a = ±(10t−1) = ±(b+t)` (north/south). Band 1 is `[9t−1, 18t−3]` (from `k95`: `L ≤ 9t−2 → 0`, `L ≤ 18t−3 → 1`), whose **length is exactly `9t−1`** — equal to the **smallest** step. Both
extremes therefore land *exactly* on a band-0 or band-2 boundary and never back inside: from `L = 9t−1`, `−(9t−1) ↦ 0` (band 0) and `+(9t−1) ↦ 18t−2 > 18t−3` (band 2); from `L = 18t−3`,
`−(9t−1) ↦ 9t−2` (band 0) and `+(9t−1) ↦ 27t−4` (band 2); every interior point is strictly worse. The conclusion's first conjunct is therefore **unsatisfiable** and the `Prop` is false on
the intended reading — it can never be inhabited, hence never proved.

**Corroboration.** The campaign enumerated **126,560** band-1 transitions for `t ∈ [4,59]`, all four directions, both colours: **0 stay in band 1**. That count is arithmetically checkable
without running anything: `8 · Σ_{t=4}^{59}(9t−1) = 8·(9·1764 − 56) = 8·15,820 = 126,560`, using `Σ_{t=4}^{59} t = 1764`. The enumeration is thus **corroboration of a one-line `omega`
fact**, not its source — the strongest form an `[E]`-tier claim can take. Caveat: **no script for it is archived**; the count appears only in `CAMPAIGN_STATE.md`'s round-32 record, and the
arithmetic above is mine.

**Consequences — the point of the row.** (1) **No single-file lane can discharge CaseI95's three assembly obligations**: `caseI95_step_open`, `caseI95_no_drift_open` (`:830`) and
`caseI95_q8_full_linear_excess_open` (`:841`) all require a band-1 successor to be band-1; closing even one band needs `pred95` extended to the **full multi-band BFS successor table** for `q
= 8`, which `CaseI95` marks TODO and which no one-file lane can supply. The last two are *downstream* of the first. (2) **Family 18 is still not proved** — and neither is family 19. Each
file's twelve class lemmas stand: single-step `phi`-advance lemmas under `k = 1` **as hypothesis**, never asserting that the successor stays band-1. The lemmas are true; the *closure* they
were meant to feed is not available. (3) **The obstruction is uniform across the ladder**: family 19's band 1 is `[10t−1, 20t−3]` (from `k96`), length `10t−2`, and the smallest legal step is
`|b96 t| = 10t−1 > 10t−2`. A round-33 lane is commissioned to make this a kernel theorem; until it exists it is **§5.3 unwritten**, not a result. (4) **What it does not touch**:
`pred95_clause_count = 12` is fine, the 18 `Classical.choice` rows are unaffected, and no class lemma in `CaseI95`/`CaseI96` is falsified.

### 3(b) A301: `43/64` is a **law for every `L ≥ 8`**, checked at five previously unmeasured `L`

`A297` measured `|cutFree 5 L|` at `L = 6, 8, 10 → 48, 172, 688`, and round 31 called the reduced ratio `43/64` a **two-point observation**. `[A301]` promotes it: append-invariance
(`a301_cutFreeBelowDec_push`, the decision depends only on the first 8 bits) gives `|cutFree (L+1)| = 2·|cutFree L|` for `L ≥ 8`, hence `|cutFree L| = 172·2^(L−8) = 43·2^(L−6)` for **every**
`L ≥ 8` — a genuine induction anchored at `A297`'s single `decide` over 256 words, not a fit.

**Independent verification (`[E]`** — the Lead's from-scratch Python re-implementation of the whole `a296` transport, every definition read from the source):

```
L=6 → 48     L=7 → 96     L=8 → 172    L=9 → 344    L=10 → 688
L=11 → 1376  L=12 → 2752  L=13 → 5504  L=14 → 11008
```

`L = 8..14` match `172·2^(L−8)` **exactly**, at **five values no prior lane ever measured** (`9, 11, 12, 13, 14`). The half-density bound was also confirmed at `L = 4..12` (`12≥8, 24≥16,
48≥32, 96≥64, 172≥128, 344≥256, 688≥512, 1376≥1024, 2752≥2048`).

**The 7 → 8 break, the sharper statement.** At every `L ≤ 7`, `|cutFree L| = 2^L − 2^(L−2) = 3·2^(L−2)`, i.e. `3/4` of `2^L`: `L = 6 → 48` (`3/4·64`), `L = 7 → 96` (`3/4·128`). At `L = 8`,
`2·96 = 192` but the truth is `172`: the plateau **drops**, so `7 → 8` is the **unique break** in the doubling and the density falls from `3/4` to `43/64 ≈ 0.671875`. **`L = 7` is `[E]`, not
`[K]`**: `A297` prints only `L = 6, 8, 10`, and `A301`'s `4 ≤ L ≤ 7` handle is a **lower** bound, not a per-`L` equality theorem. The structural cause of the drop is `[A300]`'s `k = 4`
liveness: the width-4 window is structurally vacuous for `L ≤ 7` (`ev` has at most `⌊L/2⌋ < 4` columns) and live from `L = 8`, with `00001111` the kernel witness.

**What this does not close.** The `C < 2` obligation for a **richer** word→block map is untouched: the uniform transport has rate exactly `2`, so `43/64` cannot be improved from inside it.
Front A is **advanced, not closed**.

---

## 4. WHAT ROUND 32 ADDS

1. **Front A gets an exact law.** Density pinched to `2^(L−1) ≤ |cutFree 5 L| ≤ 3·2^(L−2)` for all `L ≥ 4`, and **exactly `43·2^(L−6)`** for all `L ≥ 8`. `43/64` is a theorem, the `7 → 8`
   break is located, `C < 2` stays open.
2. **Front B's parity law is one theorem over all `P`** (even at 0, odd at 2, impossible at 1/3), with `candidateGeom` forcing `P` even. Sufficiency open; drift/phase still positional.
3. **The layer table becomes an algebraic object** — shift-additivity, prefix-count additivity from the real definition, 8-row completeness by two paths, `(4,2)` minimality with the
   `P`-period-2 exclusion new. Bookkeeping, labelled so; but "shift uniquely determines direction" arguments are now formally unavailable.
4. **Front B′ is retired *more precisely*, not revived** — extremum iff's both ways, congruence characterisation, zero locus, fiber collapse. No `o(N)` claim; the step law stays `BP145`'s.
5. **Front C's floor is pinned, its ceiling is not** — exact first-4/first-5 horizons for four words (all `[K0]`), the step **never `+2`** as a refutation, asymptotic unboundedness left
   bare.
6. **Front D extends sideways and does not advance** — family 19's prefix in the exact `CaseI84/85/95` shape, `[K0]`-inhabited, no family claimed; and §3(a) **refutes** family 18's step
   obligation.
7. **The audit layer learns to fail loudly** — `[GATE32]` scores the round-30 counting defect instead of hiding it and reconciles `PARTIAL_PRESENT` by hand; `[F9C32]` shows mutant
   sensitivity. Round 32's own cost: **no archived gate-log directory** (§0.3).

---

## 5. OPEN / UNPROVED

### 5.1 Every bare `Prop` (round-32 rows, plus two round-31 rows still open)

| # | declaration | file:line | content | status |
| :-: | :--- | :--- | :--- | :--- |
| O1 | `a300_three_points_scope` | `[A300]`:336 | conjunction of the three counted points | **not an obligation** — a scope note. *True* (conjunction of three theorems) but deliberately left a `def`, making the claim boundary machine-visible |
| O2 | `r142_asymptotic_open` | `[R142]`:285 | `∀ k, ∃ N, k ≤ rUsedUpTo blank N` | **OPEN**, never asserted nor refuted. A `0`/`+1` sequence can plateau; sources give only `∃ N, 5 ≤ …` plus persistence |
| O3 | `caseI96_step_open` | `[CI96]`:866 | family-19 universal single-step closure | **OPEN**. Only 12 prefix classes closed |
| O4 | `caseI96_no_drift_open` | `[CI96]`:877 | no drift at depth `cap96 t` | **OPEN** |
| O5 | `caseI96_q9_full_linear_excess_open` | `[CI96]`:888 | sharp linear-excess bound, `q = 9` | **OPEN** |
| O6 | `caseI95_step_open` | `[CI95]`:819 | family-18 universal single-step closure | **REFUTED as literally stated** (§3(a)) — unsatisfiable, so never inhabitable, hence never provable |
| O7 | `caseI95_no_drift_open`, `caseI95_q8_full_linear_excess_open` | `[CI95]`:830,`:841` | family-18 drift and excess bounds | **OPEN**, and *downstream of O6*, which cannot supply the closure |
| — | `a300_MatchAtUniform` | `[A300]`:75 | `MatchAt k p p p p`, parameterised | **not an obligation** — a predicate definition with a `Decidable` instance; the reason `def:Prop = 2` (§0.2) and `[GATE32]` says `PARTIAL` (§1 L2) |

**Families 18 and 19 are not proved.** No row here licenses "family 18", "family 19", "a family-18/19 class" or "the eighteenth/nineteenth family". Both files repeat `族 1x 未证明，禁止计入族账`.

### 5.2 Every round-32 number that is a **measurement**, not a theorem

| measurement | where | tier | why not a theorem |
| :--- | :--- | :--- | :--- |
| `L = 7 → 96`; `L = 9,11,12,13,14 → 344,1376,2752,5504,11008` | Lead's round-32 record, independent Python | `[E]` | kernel content is `172` at `L = 8` (`A297`, imported) plus `A301`'s induction from it; the six other points corroborate the law, they are not it |
| `L = 4, 5, 7` also attain `3/4` | same; `[A301]`'s closed form `3·2^(L−2)` | `[E]` | `a301_L6_unique_tight` claims uniqueness **only over `{6,8}`**, as its docstring says |
| 126,560 band-1 transitions, `0` stay in band 1 | round-32 record | `[E]`, **no archived script** | the arithmetic `8·Σ(9t−1) = 126,560` and the no-self-loop are independently checkable (§3(a)); the enumeration adds only corroboration |
| `rUsedUpTo` table `N = 0..29`, four words | `[R142]` header, `#eval` probe | `[E]` | the kernel pins **two points per word** for `T4` and two for `T5` |
| `m95`/`m86` zero sets, `FAM18_TMIN=5`, `71/72` window mentions, mutant kills | `[F9C32]`, `[F9-32]` | `[E]` | self-declared: *"Nothing here enters the Lean trust base"* |
| `48/172/688`, `2^(L−2)`, thresholds reproduced | `[F9C32]` | `[E]` | independent re-derivation of **theorem** values — raises confidence, not tier |
| `1 PASS + 7 PASS_PARTIAL` | `[GATE32] --all` | tool, round **31** only | round 32's modules are outside its manifest (§0.4, §1 L2) |

### 5.3 Named, derivable, and **deliberately unwritten** (so no future round can claim them)

* **The family-18/19 band-1 no-self-loop as a theorem**: `k95 t L = 1 → k95 t (L + lam95 t d) ≠ 1`, and the `k96` analogue — one `omega` interval case-split per direction, with an inhabited
  antecedent. The reasoning is complete in §3(a); the **theorem is not written**, so §3(a) rests on prose plus an unarchived enumeration.
* **The `L ≤ 7` equality**: `4 ≤ L ≤ 7 → |cutFree 5 L| = 3·2^(L−2)`. `A301` proves only `≥ 2^(L−1)` there; the equality needs the width-4 condition to be vacuous (`⌊L/2⌋ < 4`), which is
  `[E]` plus one line. Carried forward from round 31's A300 obligation, still unwritten.
* **The `7 → 8` break as a theorem**: `|cutFree 5 8| ≠ 2·|cutFree 5 7|` needs `L = 7`'s value, which is `[E]` (§5.2). Until both sides are `[K]`, "the unique doubling break" is a measurement
  with a mechanism.
* **The `prunePrefix` form of the parity law**: `[S100]`:194 gives `prunePrefix P k w = headingConj && driftConj && phaseConj` by `rfl`, so `[S103]`'s, `[S106]`'s and `[S108]`'s theorems
  lift by two `Bool.and_eq_true` steps. **No module has written it** — third round running.
* **Firstness of each `T4`/`T5`** — two lines from `r142_nondecreasing_general` plus each endpoint pair.
* **The semantics of `s108_forcedParity`'s code `2`.** It means "no word passes"; the content is `s108_no_odd_P_candidateGeom` plus residue-1/3 emptiness, and the `(1,2)`,`(3,2)` rows are a
  **naming convention**, not a third parity value. Quoting the table as "four parity classes" misreads it.

**5.4 Unchanged by round 32** (from delta 4 §4.4, so the register stays complete): `S87.survivorComplete 24 12`; `s93_no_consistent_word_24`; `¬ ConsistentWord 24 w`; the `2^24` enumeration
is still exponential (the parity law removes a constant factor); meet-in-the-middle still lacks a compact representation of the half-word feasible set; `C < 2` for a richer word→block map;
`rUsedUpTo ≤ 3` in general form (false); the rank-1 corridor (empty at `N = 9`, un-inhabited at `N ≥ 10`); family 17's assembly obligations with `cap86` still BFS-derived `[E]`; and
**every** family-18/19 obligation (§5.1 O3–O7).

---

## 6. The counts, the Σ spine, and the Lead's self-corrections

**6.1 Σ spine, recomputed this wake.** **2,952 lines / 144,319 bytes / 150 `#print axioms` rows / 37 zero-axiom / 18 `choice` / 6 `def:Prop` / 144 theorems.** Every cell came from `wc`,
`stat`, `grep -c` or `md5sum` against the module or its `/tmp` log in this session; `150` and `37` also cross-check against §0.2's partition table (`37 + 29 + 66 + 18 = 150`).

**6.2 COUNT DISAGREEMENTs — two, both enumerated.**

* **#1 — `[BP146]` line count.** Record (`CAMPAIGN_STATE.md`, round-32 closeout table **and** the P5 acceptance paragraph): **287**. Measured: **248** (`wc -l`), 10,880 B, file ends in `\n`.
  The record's 287 is `[BP145]`'s count from delta 4 §0.2. **Both sides listed; 248 is used throughout.**
* **#2 — `[A300]` `def:Prop` count.** Record and lane `.summary`: **1** (only `a300_three_points_scope`). The campaign's own arity-aware pattern (§0.1) matches **2**, the second being the
  parameterised `def a300_MatchAtUniform (k : Nat) (p : Row) : Prop`. **Both sides listed; this file reports 2** and names both. Same class as `[GATE32]`'s `PARTIAL` on `a298_MatchAtUniform`
  (§1 L2): a spec whose *intent* is "bare obligation" and whose *pattern* also catches predicate definitions. I do not call the lane wrong — I call the pattern authoritative, because delta 4
  already ruled that way for A298, and a Σ that changes its pattern between rounds is not a Σ.

Everything else in §0.2 agrees with the record: all seven md5s, all line counts except `[BP146]`, all seven `printed` totals, all zero-axiom counts (2, 4, 7, 2, 3, 10, 9), and `choice = 18`.
**No third disagreement found.**

**6.3 The Lead's own corrections, carried forward.** Round 32's Σ-verification of `[D4]` forced a recount of **round 31**'s zero-axiom tallies and **two of the Lead's own published counts
were wrong**: `[A298]` recorded **2** → truth **3** (`a298_toBlock_uniform`, `a298_cnt_pair_eq_one`, `a298_bool_ne_iff_not_iff_true`); `[R141]` recorded **6** → truth **5** (the four
`r141_threshold_*` plus `r141_threshold_table_dec_true`). Both are corrected in the round-31 record and must **not** be re-quoted from delta 4's prose. This is the second self-refutation
class in two rounds (round 30 corrected a published density number; round 32 corrects two of the Lead's own tallies) and the reason §6.1 exists: **a hand-counted gate is only as good as its
recount**, and an independent Σ caught it.

**6.4 `Round139`: installed 09:53, re-verified `63/63`, global obligation still bare.** `persist-c/Round139RankOneRungNine.lean` (856 lines, md5 `dee5191586e7`) is round **29**'s P6 lane,
installed during round 31 at **09:53** and **recompiled** during round 32 because its original compile log had never been saved: `EXIT=0`, **`63/63`**, 0 errors, 0 warnings, 0 `sorryAx`, md5
byte-stable. I recounted the now-archived log: `[]`=1, `[propext]`=38, `[propext, Quot.sound]`=9, `+choice`=15, total 63 — delta 4's `†` caveat is **retired**, with the recount in §0.3's own paragraph. Its content stands: the
`N = 9` cell of the rank-1 corridor is **empty** (`r139_N9_cell_empty`, `:698`); any rank-1 counterexample has `10 ≤ N` (`:727`); the hypothesis is **inhabited** at `N = 9` by `twoBlack`
(`:765`), so emptiness is not vacuous. **Its global obligation is still a bare `Prop`**: `r139_unicyclic_revisit_le_one_open` (`:757`), `∀ s N, rUsedUpTo s N = 1 → revisitCount s N ≤ 1`, is
**never asserted** — if true the corridor is empty for all `N`; if false the sharp bound is the first inhabited `N ≥ 10`. The header's "no corridor inhabitant up to `N = 32`" remains
**prose** and is not recomputed here.

---

## 7. One licensed sentence

The following is the **only** sentence in this document offered as an externally quotable conclusion. Everything in §2 is conditional on its stated hypotheses and on the reader accepting the
kernel.

> Round 32 proves two structural laws about the width-5 cut-free census under the fixed uniform transport:
> the census satisfies `|cutFree 5 L| = 172 · 2^(L−8)` for **every** `L ≥ 8` — a genuine induction from
> append-invariance, upgrading the previously measured two points `L = 8, 10` and independently confirmed
> against brute force at `L = 9, 11, 12, 13, 14` — so that the density is exactly `43/64` from `L = 8` on,
> and it satisfies the matching bound `2^(L−1) ≤ |cutFree 5 L|` for every `L ≥ 4`, pinching the density
> into `[1/2, 3/4]` and locating the doubling break uniquely at `L = 7 → 8`; together with a unified kernel
> theorem forcing the geometric candidate filter's popcount parity from `P mod 4` over all `P` (even at
> `0`, odd at `2`, impossible at `1` and `3`, both live classes inhabited), the extremal characterisation
> of the retired port quantity `Q = N − 2·popcount` (extremum iff's, achievable-set congruence, zero
> locus, popcount-fiber collapse), and the per-word rank-used first-4 and first-5 horizons with a kernel
> refutation of any `+2` step.

Every clause is one of the ten rows above; none of it is `[E]`; and it contains **no** word about a family, about closing a front, about a `C < 2` counting law, about `2^24`, or about
proving any `def : Prop`. In particular it does **not** say that `caseI95_step_open` is provable — §3(a) says the opposite — and it does **not** say that `43/64` can be improved.
