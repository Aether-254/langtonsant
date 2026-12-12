# Preprint v11 — Appendix R, delta 12: round 39's twelve rows, the one integrity retraction, and the `REJECTED` row that a green 26/26 axiom printout was hiding

**Lane:** F10, round 40 (paper / release draft), dispatched by round 39's F10 slot. **Owned file:** this one, created. **No other file touched, renamed, edited, compiled or deleted** — no `.lean` written, no `.olean` installed, no `lake build`, no `SingleBlackEarly`/`SingleBlackFull` opened. **Snapshot of `research/CAMPAIGN_STATE.md`:** `2026-12-10 20:53:11 +08:00`, **8,230 lines / 1,317,551 B / md5 `556d389a3eb77327b057af967a0eff1a`**. **Round-39 record:** `:7886`–`:8180`. **Round-40 record:** `:8181`–`:8230` (it did not exist when round 39 wrote its own tail — see §0.3).

**What this delta is for, stated first because it is the point of the lane.** Round 39 is the round in which the campaign **retracted one of its own sentences** (`:2718`, "ALL 13 … `VERIFIED UNSAT`") and in which the paper lane's job therefore stops being "grade the lanes" and becomes **"grade the record against the bytes, including the bytes that the record says are gone."** Three of the findings below are of that second kind: a `REJECTED` module whose gated md5 no longer exists on disk (§1 L11, §6 PC5), a tool quotation whose two halves come from two different output modes (§6 PC1), and a "prediction" that the module proves as a theorem while its own ceiling paragraph calls it "the recurrence's output" (§6 PC4).

**Predecessor:** `research/PREPRINT_V11_DELTA_V11.md` — **727 lines, 93,845 B, md5 `10559d6d0b96127f9b99680ccc78de5e`**, re-measured this pass. Its footer claims `head -n -3 | md5sum` = `306c9a377e5fa6eeea07b2f7def6eeed`; I recomputed **`306c9a377e5fa6eeea07b2f7def6eeed`** — **verified**, third consecutive delta whose footer survives an outside check. Its skeleton, scope tags, `LICENSES`/`DOES-NOT-LICENSE` pairing and Σ-refusal are carried forward **in shape**; its round-38 content is settled and is not restated here.

**Verbs used:** `wc`, `stat`, `md5sum`, `grep`, `ls`, `find`, `sed`, `awk`, `head`, `tail`, `date`, plus **three runs of the round-39 gate tool itself** (`scripts/gate_round39.py --selftest`, `--quiet`, and its default batch mode), disclosed because they are executions. The tool's own AST audit prints `AST_AUDIT_ALLOWED subprocess=0 subprocess_run=0 os.system=0 eval=0 exec=0 compile=0` and `AST_AUDIT subprocess=0 os.system=0 eval=0 exec=0 other=0`, so those three runs started **zero** child processes and compiled nothing; I confirmed that by reading the AST-audit lines, not by trusting them. I did **not** run `scripts/fam_census_round39.py` (F9's producer is still writing its own bytes — §2.3).

---

## 0. Reading guide

### 0.1 Scope tags

Unchanged from delta 11 §0.1: `[K]` kernel theorem · `[K0]` kernel, axiom-free · `[KD]` kernel whose content is a finite `decide` · `[O]` open `def … : Prop`, never asserted · `[E]` external computation outside the kernel · `[P]` **provenance not resolvable** (an md5 the record asserts and the disk no longer carries) · `[N]` no artifact · `[R]` rejected at the gate · `[M]` missing.

Provenance of a log: `[L]` = Lead compile of the accepted bytes, attested by `research/gate-logs-2026-12-10-round39/README.md` **and** — from `A314` onward — by a `# LEAD-GATE <module> <iso-time> <command>` header written **inside** the log (`gate_A314.log:1`). That header is round 40's process fix, decided in round 39 (`:7975`, action 3) and applied at its first opportunity; the eight accepted round-39 logs **predate** it and are `[L]` on the README's word alone, which is one notch weaker and is stated rather than glossed.

**A `def : Prop` is never a theorem here.** Round 39 adds a three-class rule that I adopt for every row below (§3, rule 6): a **nullary** `def : Prop` whose docstring marks it OPEN is `DECLARED_OBLIGATION` and never degrades a verdict; a **parameterised** `def … : Prop` is a `PREDICATE`, not an obligation; a printed name with no declaration, or an obligation **asserted** anywhere, is a real defect.

### 0.2 Citation key — fourteen deliverables, eight accepted Lean modules, two evidence/tool rows, one rejection, one retraction

Every cell 实测 this pass from module bytes and log bytes.

| key | lane | module / artifact | md5 | lines | bytes | prints | zero-ax **thm** | `choice` | log | prov |
| :--- | :-: | :--- | :--- | ---: | ---: | -: | -: | -: | :--- | :-: |
| `[S116]` | P4 | `persist-b/S116CandidateGeomNecessityBundle` | `0e726808e298` | 194 | 9,640 | **8** | **0** | **0** | `round39/gate_S116.log` | `[L]` |
| `[CI107]` | P6 | `persist-d/CaseI107Family21Prefix` | `c4a8f79226a2` | 942 | 53,516 | **39** | **6** | **18** | `gate_CaseI107.log` | `[L]` |
| `[CI106]` | P5 | `persist-d/CaseI106Family18BandOneInhabitation` | `96bb3516a4aa` | 1,136 | 44,449 | **125** | **4** | **0** | `gate_CaseI106.log` | `[L]` |
| `[R150]` | P3 | `persist-c/Round150CorridorSymbolicReduction` | `c017d646c1b2` | 430 | 19,779 | **19** | **2** | **10** | `gate_Round150.log` | `[L]` |
| `[CI108]` | P9 | `persist-d/CaseI108Family20BandOneTable` | `faca83d1a576` | 1,585 | 60,753 | **152** | **12** | **0** | `gate_CaseI108.log` | `[L]` |
| `[BP153]` | P2r | `persist-bprime/BP153VoltageWalkBallot` | `3f6eb82163c2` | 342 | 16,033 | **14** | **3** | **0** | `gate_BP153.log` | `[L]` |
| `[A316]` | P8 | `persist-a-width/A316CutFreeTenFirstCell` | `28cf49d098cd` | 366 | 16,841 | **21** | **4** | **0** | `gate_A316.log` | `[L]` |
| `[A315]` | P7 | `persist-a-width/A315CutFreeTransferRecurrence` | `00f32294cac0` | 465 | 21,785 | **42** | **9** | **0** | `gate_A315.log` | `[L]` |
| `[A314]` | P1 | `persist-a-width/A314CutFreeEightThirteen` | **`5012fca9d73d`** (disk) / `444a11db05cf` (**`[P]`**, gated) | 418 | 19,541 | **26** | **0** | — | `gate_A314.log` | `[R]` |
| `[GATE39]` | F8 | `scripts/gate_round39.py` + `research/GATE_TOOL_ROUND39.md` | `6bd9458866e9` / `1f47d70219a8` | 1,995 / 423 | 90,426 / 26,889 | — | — | — | run by me, 3× | `[E]` |
| `[F11]` | F11 | `research/DAYTONA_RT5090_SYNTHESIS.md` | `544914f3941b` | 349 | 37,670 | — | — | — | not a compile | `[E]` |
| `[RETR]` | Lead | `CAMPAIGN_STATE.md:2718` + `/root/sat-m1/` | — | — | — | — | — | — | ledger + pipeline log | `[E]` |
| `[F9R39]` | F9 | `scripts/fam_census_round39.py` | `fc2593d1f68f` | — | 101,027 | — | — | — | **report absent** | `[N]` |
| `[D11]` | F10 | `research/PREPRINT_V11_DELTA_V11.md` | `10559d6d0b96` | 727 | 93,845 | — | — | — | footer **verified** | paper |
| **Σ(8 of 8 accepted)** | — | the eight accepted round-39 Lean rows | — | **5,460** | **242,796** | **420** | **40** | **28** | 8 of 8 | all `[L]` |
| **Σ(2 carried, r38)** | — | `[R149]` + `[CI105]` | — | 2,486 | 96,194 | **278** | **8** | **15** | 2 of 2 | all `[L]` |

Arithmetic, printed here so it can be checked without the cells: lines `194+942+1136+430+1585+342+366+465 = 5,460`; bytes `9,640+53,516+44,449+19,779+60,753+16,033+16,841+21,785 = 242,796`; prints `8+39+125+19+152+14+21+42 = 420`; axiom-free theorems `0+6+4+2+12+3+4+9 = 40`; `choice` rows `0+18+0+10+0+0+0+0 = 28`. The two carried rows are the numbers the tool itself printed (`SIGMA_TOTALS printed=278 theorem-rows=278 def-rows=0 def-Prop-rows=0 zero-axiom-rows=8 AXIOM-FREE-THEOREMS=8 choice-rows=15`), and `158+120 = 278`, `1+7 = 8`, `15+0 = 15` — a **two-path agreement**, because I summed the eight new rows by hand from eight separate logs and the tool summed two other rows from the same archive by a different code path.

**`Σ(10 of 10 .lean rows, this pass) = 698 printed rows · 48 axiom-free theorems · 43 `choice` rows.** Domain printed in the cell because the round dispatched **14** lanes and only **10** produced `.lean` bytes that reached a log; the other four are one `NULL`, one rejection, one tool, one evidence note. The 698 is **not** a quality number and must never be quoted without its domain: it is dominated by three Front-D tables (125 + 152 + 39 = 316) whose rows are per-clause witnesses, i.e. instances, not theorems about all `t`.

### 0.3 Two things this brief says that the disk contradicts, and one it says that the disk confirms

1. **"the round whose record is the LAST section"** — **no longer true, and not because anyone erred.** The record is **8,230 lines / mtime `20:53:11`**; the round-39 section ends at `:8180` and a **round-40 heartbeat** occupies `:8181`–`:8230`. That section is where the `A314` verdict actually lives (`:8195`–`:8212`), because the gate ran at `20:50:41` and the log it wrote has an mtime of `20:50` — *after* round 39's own close. So the `A314` rejection is a **round-40 row about a round-39 lane**, and this delta files it that way rather than back-dating it into §1's round-39 domain.
2. **"`A314CutFreeEightThirteen.lean` (md5 `444a11db05cf0f80b82a799b68f96714`)"** — **that md5 is not on this disk.** `md5sum` on the path gives **`5012fca9d73d560084bb5d6dad67e642`**, 418 lines, 19,541 B, mtime `20:51:51.840`. The record knows this and says it (`:8187`, `:8209`), and says the gate is about the **20:47 snapshot**. `grep -rn '444a11db05cf0f80b82a799b68f96714' .` returns **one** hit: `research/CAMPAIGN_STATE.md:8195`. A digest whose only copy is the sentence asserting it is `[P]`, and §7 carries it there.
3. **Daytona "nothing newer than 12-09 23:01"** — **confirmed, and I re-measured it**: `ls -la --time-style=full-iso research/daytona-2026-12-08/` newest entry is `SUMMARY.md` at `2026-12-09 23:01:51.396 +0800`; `find research/daytona-2026-12-08 -newermt '2026-12-09 23:01:52'` returns **empty**. §5.

---

## 1. The round-39 delta: twelve rows, each with its pair

### L1 `[S116]` — the odd residue classes are **empty**, and "empty" is strictly stronger than the dichotomy the brief asked for (194 ls · `0e726808e298` · `[L]` 1 s)

**PROVED (`[K]`, zero `choice`).** Eight theorems, all composition, no `decide` leaf:
`s116_necessity_bundle` (`:93`) = the two-class necessity law as one conjunction, by `exact`-composition of `S103` and `S106` (`:96`–`:102`);
`s116_residue1_no_candidateGeom` (`:108`) and `s116_residue3_no_candidateGeom` (`:116`), each one `omega` step from **`S108.s108_no_odd_P_candidateGeom`**;
`s116_no_residue1_word` (`:125`) and `s116_no_residue3_word` (`:136`), the explicit `¬ ∃ P w, P % 4 = k ∧ candidateGeom P w = true`;
`s116_not_a_criterion` (`:151`), a one-line restatement of `S115.s115_residue0_even_not_sufficient`, i.e. **the negation of an inhabited statement** and therefore a refutation rather than a vacuous `∀`;
and both sides inhabited — `s116_residue0_inhabited` (`:160`, `(24, maskWord 0x2842)` via `S103`) and `s116_residue2_inhabited` (`:167`, `(26, maskWord 1)` via `S106`). I opened the two witnesses' source lines to check the numerals: `S103SurvivorPopcountParity.lean:198`–`:204` refines `⟨24, S87.maskWord 0x2842, …⟩` and `S103…:180` is `… (S87.maskWord 0x2842) 24 % 2 = 0`; `S106CandidateGeomParityResidueTwo.lean:183` is the residue-2 witness. The predicate is the **real** one: `S87PrunedEnvelopeKernelNoWords.lean:120`–`:121` is `def candidateGeom (P : Nat) (w : Nat → Bool) : Bool := decide ((wordTrace w P).2 = .north) && decide (wordDrift P w ≠ (0,0))`, and the file contains **zero** local `def candidateGeom|countTrue|maskWord` (only mentions, at `:54`–`:55`, `:158`, `:165`).

**LICENSES** — (i) **front B's odd residues are dead**, as an `∃`-negation, on the real predicate; the brief's requested "prove a parity law **or** refute one" has a third answer — **the class is uninhabited** — and that answer is what the file proves and what a paper may state. (ii) The `P % 4 = 0 / 2` necessity law survives as a **bundle** with both sides inhabited, which is the shape a release body needs. (iii) The criterion question is closed on the negative side **without** re-proving it: `s116_not_a_criterion` is literally `S115`'s theorem, so `S115` and `S116` cannot drift apart. (iv) A method point worth naming: `8/8` printed with **zero** axiom-free rows is the honest outcome for a pure-composition file, and the record records it rather than padding it (`:8007`).

**DOES NOT LICENSE** — sufficiency in any residue class; any `survivorComplete` or `ConsistentWord` census statement; any highway, period or density claim; **and not the word "new" for the emptiness**. `S108.s108_no_odd_P_candidateGeom` (`S108CandidateGeomAllResidues.lean:165`–`:168`: `(hP : P % 2 = 1) : S87.candidateGeom P w = false`, proved by `cases` on the predicate) already forced `P` even in round 31, and `S108`'s own docstring already tabulates the four residues as `(0, even), (1, impossible), (2, odd), (3, impossible)` (`S108…:26`–`:29`). What `S116` adds is the **explicit emptiness form** and the bundle. See §6 PC2.

**AXIOM PROFILE** — `[]` **0** · `[propext]` **3** · `[propext, Quot.sound]` **5** · `choice` **0** · `sorryAx` **0** · 8 rows, `3+5 = 8`. 实测 from `gate_S116.log` (8 lines, no preamble). Zero `decide` tactics in the source: `grep -n decide` returns six lines, all prose (`:8`, `:17`, `:64`, `:66`, `:92`, `:149`).

### L2 `[CI107]` — family 21's prefix exists, is **39/39**, and is **not** a family result (942 ls · `c4a8f79226a2` · `[L]` 11 s)

**PROVED (`[K]`, 6 axiom-free).** Parameters `a107 = 13t−1` (`:85`), `b107 = 12t−1` (`:86`), `c107_params = 13` (`:90`), `m107 = 2⌊(t−1)/2⌋−2` (`:92`), `cap107 = 37t−3+m107` (`:93`); four run bounds `k107_r0…r3` (`:161`–`:170`); the staircase potential `phi107` (`:146`) with `phi107_reduce` (`:151`); and **twelve** single-step class lemmas `case107_{E,W,N,S}_b1_r*` at `:342`, `:385`, `:428`, `:471`, `:514`, `:557`, `:600`, `:643`, `:686`, `:729`, `:772`, `:815`. `pred107` over the documented prefix clause lists is `:319`; `pred107_clause_count` (`:335`) proves `3+3+3+3 = 12` by `decide` — **counting, not completeness**, and the theorem's own docstring says so.

**The registry identification, read by me and not by the lane:** `FamilyLadderRegistry.lean:68`–`:69` is `def famLadder (n : Nat) (a b : Int) : Prop := ∃ t : Int, 4 ≤ t ∧ a = ((n : Int) - 8) * t - 1 ∧ b = ((n : Int) - 9) * t - 1`; at `n = 21` that is `(13t−1, 12t−1)`, `q = c−2 = 11`, which is what the file's header states (`:4`–`:16`) and what the brief asked for. The lane's own `NO CONFLICT` verdict (`:21`–`:23`) is therefore right, and it also carries the provenance correction that `CaseI96Family18Assembly.lean` is **misnamed** (its content is family 19, `(11t−1, 10t−1)`) — the second round in a row in which a lane caught a filename that lies.

**LICENSES** — the prefix layer of family 21 as **twelve isolated single-step obligations**, each with the parity fact `m107_even` (`:183`) in scope; the potential and its reduction; the clause inventory as a numeral. It licenses **re-dispatch**: a future lane inherits the twelve class lemmas and owes only the successor table, the cover, no-drift and the sharp excess.

**DOES NOT LICENSE** — **family 21 in the family ledger.** The three obligations are bare `def : Prop`s — `caseI107_step_open` (`:863`), `caseI107_no_drift_open` (`:874`), `caseI107_q11_full_linear_excess_open` (`:885`) — and `grep -n` over the whole file returns **four** hits for each: the header mention (`:39`–`:40`) and the definition. Nothing asserts them; nothing prints them. The file's own header puts the ban in two languages (`:41`–`:43`, `:57`–`:58`): *"族 21 未证明，禁止计入族账"* — family 21 is not proved, forbidden in the family ledger. Also not licensed: any `t`-universal claim from the twelve lemmas (they are per-class, not a cover), and any completeness reading of `pred107_clause_count = 12`.

**AXIOM PROFILE** — `[]` **6** · `[propext]` **3** · `[propext, Quot.sound]` **12** · `[propext, Classical.choice, Quot.sound]` **18** · `sorryAx` **0** · 39 rows, `6+3+12+18 = 39`. The six axiom-free rows are `pred107_clause_count`, `a107_spec`, `b107_spec`, `m107_spec`, `cap107_spec`, `c107_params_spec` — I re-derived that list from the log rather than reading the record's. The 18 `choice` rows are the `Int`/`omega` template, **not** hand-introduced.

### L3 `[CI106]` — family 18 band-1 holds at **every** `t ∈ {4,5,6}`, so the failure set is **empty** (1,136 ls · `96bb3516a4aa` · `[L]` 3 s)

**PROVED (`[K]`, 4 axiom-free, `choice` 0).** **36 band-1 clauses × t ∈ {4,5,6} = 108 witness theorems**, each `ci106_<clause>_t<n> : ∃ L, <clause> <n> L = true` closed by an explicit `⟨L, by decide⟩` — a real existence statement, not `:= True`. Measured: `grep -c '^theorem ci106_.*_t[456] '` = **108**; total `ci106_*` theorems = **121**. Six **symbolic** uniform-in-`t` lemmas — `:754` (`E_b1_r1`, `L = 10t−1`), `:771` (`E_b1_r8`, `17t−1`), `:788` (`N_b1_A`, `9t`), `:805` (`N_b1_eq`, `10t−2`), `:818` (`W_b1_r8`, `17t−1`), `:835` (`S_b1_r8`, `17t−2`) — each carrying `m106_even` at `:756`, `:773`, `:790`, `:807`, `:820`, `:837` respectively (all six, measured one by one), and `grep -c 'clear.*m106'` = **0** over **117** `obtain ⟨ze, hme⟩ := m106_even` sites.

**The negative-space result, which is the round's cleanest.** All 36 clauses hold at `t = 4`, `5` **and** `6`; therefore the failure set is **empty** and the brief's demanded "one bare `def : Prop` per failing clause" has **nothing to declare**. The record reports this as a finding rather than a hole (`:8050`–`:8051`), and it is right to.

**LICENSES** — band-1 **non-emptiness** at three concrete `t` and, symbolically, at every `t ≥ 4` for six canonical witnesses; `ci106_band1_count_eq = 36` (`:303`, axiom-free, `decide`); the matrix conjunction (`:1003`) and `ci106_band1_matrix_all_hold`; and the parity discipline (`m106_even` never `clear`ed) as the template's correct shape.

**DOES NOT LICENSE** — band-1 **truth** (this is a mechanically extrapolated table, **not** BFS-cross-checked); family 18 in the ledger (the file says so in a theorem name, `ci106_enters_no_ledger`); bands 2/3; global `min_t` minimality; the three carried `step`/`no_drift`/`q8_full_linear_excess` obligations. And two specifics a paper must not blur: `L = 17t − 1` **only** from `t = 3` (see §6 PC3, where I re-derive the failure at `t = 1` and `t = 2` **from the file's own clause**) and the uniform lemmas are stated at `4 ≤ t`, the family-canonical bound, **not** at `t ≥ 3`.

**AXIOM PROFILE** — `[]` **4** · `[propext]` **5** · `[propext, Quot.sound]` **116** · `choice` **0** · `sorryAx` **0** · 125 rows, `4+5+116 = 125`. **First Front-D module in this stretch with `choice` = 0** (against `CaseI95` 18/35 and `[CI107]` 18/39), so "the `Int`/`omega` template costs `choice`" is a **template choice, not a necessity** — the record says exactly this (`:8045`) and it is worth keeping in the release body's method paragraph.

### L4 `[R150]` — the corridor's four named obligations are **one** Prop, proved so by `rfl` (430 ls · `c017d646c1b2` · `[L]` 1 s)

**PROVED (`[K]`, 2 axiom-free, **no `decide` leaf at all**).** `corridor_global_open` (`:120`–`:121`) is `∀ (s : State) (N : Nat), rUsedUpTo s N = 1 → revisitCount s N ≤ 1`, and `r150_corridor_global_open_eq_r137` (`:124`–`:126`) closes it with a bare **`rfl`** against `LangtonsAnt.Round137.r137_unicyclic_revisit_le_one_open`. Its docstring names the other two members of the family (`Round136`, `Round149`) and the file `open`s `LangtonsAnt.Round137` at `:105`. **That is a de-duplication of the ledger done in the kernel**: Front C has one open global gate, not four.

**`r150_N11_counterexample_confines`** (`:260`–`:266) is the substantive theorem and I read its statement and proof: from `rUsedUpTo s 11 ≤ 1` and `2 ≤ revisitCount s 11` it concludes the **eight**-conjunct `rUsedUpTo s 10 = 1 ∧ revisitCount s 10 = 1 ∧ rUsedUpTo s 11 = 1 ∧ revisitCount s 11 = 2 ∧ VupTo s 11 = VupTo s 10 ∧ EupTo s 11 = EupTo s 10 ∧ firstEdgeAt s 10 = false ∧ freshLand s 10 = false`. It is built from `Round149.r149_N10_cell_empty` (**imported**, at `:210`–`:213`, not re-decided), monotonicity (`:150`), the 1-Lipschitz law `frontC_revisit_lipschitz`, `frontC_three_way_conservation`, `frontC_VupTo_ge_one` and the tree shape, and it **derives** `VupTo s 10 = 9` on the way.

**LICENSES** — one Prop where the record had four; the N = 11 cell reduced to **one finite input** (`r150_N11_step_obstruction_open`, `:314`, bare, never asserted, never printed) with the implication proved (`r150_N11_cell_empty_of_step_obstruction`, `:320`); a rank-0 branch that is genuinely proved (`r150_rank_zero_tree_shape` `:172`, `r150_rank_zero_revisit_le_one` `:177`); and a **symbolic** Front-C module that costs 1 s where `[R149]` cost 1,350 s.

**DOES NOT LICENSE** — the corridor. `r150_corridor_conditional (H : corridor_global_open)` (`:199`–`:201`) is proved **by applying `H` directly** in the rank-1 branch (`exact H s N h1`); the work is the rank-0 branch and the N = 11 confinement, so this is an honest **reduction to one Prop**, not an independent proof. Also not licensed: any unconditional N = 11/12 emptiness; any global finite rank cap (known false); `undMult ≤ 2` from `rUsedUpTo ≤ 1` alone; and — this is the one that will be misquoted — **"the shape lemma"** unconditionally, which the record's own lane-correction retracts (`:8072`).

**AXIOM PROFILE** — `[]` **2** · `[propext, Quot.sound]` **7** · `[propext, Classical.choice, Quot.sound]` **10** · `sorryAx` **0** · 19 rows, `2+7+10 = 19`. The two axiom-free rows are `r150_corridor_global_open_eq_r137` (a `rfl`!) and `r150_N10_rank_one_witness` (the sharpness witness at `tbBoard`, `N = 10`). `grep -n '\bdecide\b'` on the source returns **two** lines, both in the header's prose (`:80`–`:81`).

### L5 `[CI108]` — family 20's table is **66 clauses** and **152 rows**, and both rulers are right (1,585 ls · `faca83d1a576` · `[L]` 4 s)

**PROVED (`[K]`, 12 axiom-free, `choice` 0).** Band-0 = **22**, band-1 = **44**, total = **66**, each by `decide` and each **axiom-free**: `ci108_band0_count_eq` (`:662`), `ci108_band1_count_eq` (`:663`), `caseI108_clause_count_eq` (`:664`, `= 66`). **132 per-clause witness theorems** = 66 clauses × `t ∈ {4,5}`, each with the parity fact kept in context. Three **nullary documented** obligations (`ci108_step_open_obligation` `:1398`, `ci108_no_drift_open_obligation` `:1409`, `ci108_q10_full_linear_excess_open_obligation` `:1420`) plus two **parameterised predicates** (`ci108Band0Holds` `:1211`, `ci108Band1Holds` `:1243`) — under §3 rule 6 the first three are `DECLARED_OBLIGATION`, the last two `PREDICATE`, and neither class degrades the verdict.

**The ruler, said in the same sentence as both numbers.** "66/66" is a **clause** count; the axiom block has **152** rows (132 witnesses + 2 inhabited + 18 structural). The record states both and names which is which (`:8084`), and the README repeats it (`gate-logs…/README.md:84`–`:86`). **This is the D5 defect class handled correctly**: not "which number is right" but "which ruler is quoted".

**The arithmetic cross-check I ran, because a mechanically extrapolated table is exactly where a wrong count hides.** The header's own band decomposition (`:36`–`:39`) is band 0 = `W_b0(A + r1..r10, 11) + S_b0(A + r1..r10, 11) = 22` and band 1 = `E_b1(r1..r10, 10) + N_b1(A, eq, r1..r10, 12) + W_b1(A, r1..r10, 11) + S_b1(A, r1..r10, 11) = 44`. The campaign's two settled tables give `band-0 = 2q+2` and `band-1 = 4q+4` (q = 8 → 18, 36; `[CI105]`'s 54 = 18+36). At **q = 10**: `2·10+2 = 22` and `4·10+4 = 44` — exactly the measured values. So the split is consistent with the same linear law at both rungs. That is **arithmetic coherence, not truth**: nothing here is BFS-checked.

**LICENSES** — the q = 10 split as numerals; the parity trap carried **134** times and cleared **0**; and one more instance of the `2q+2 / 4q+4` law, which is now the campaign's only cross-family **counting** regularity and is *still* not a theorem about clauses.

**DOES NOT LICENSE** — family 20 in the ledger; anything at `t ≥ 6`; bands 2/3; any BFS cross-check; completeness of any kind; and the **brief's** "54 = 18 + 36" figure, which is q = 8 and which the lane explicitly refused to copy (`:40`–`:41`) — the tenth brief correction of the round and the one most likely to have produced a wrong file.

**AXIOM PROFILE** — `[]` **12** · `[propext]` **2** · `[propext, Quot.sound]` **138** · `choice` **0** · `sorryAx` **0** · 152 rows, `12+2+138 = 152`. The twelve axiom-free rows are exactly `a108_spec`, `b108_spec`, `cap108_spec`, `m108_4`, `m108_5`, the three count theorems, the two witness-array length theorems, `ci108_inhabited_band0`, `ci108_inhabited_band1` — re-derived from the log, not read off the record.

### L6 `[BP153]` — the retired front pinned **algebraically**, with item 2 **delivered short and said so** (342 ls · `3f6eb82163c2` · `[L]` 1 s)

**PROVED (`[K]`, 3 axiom-free, `choice` 0).** Item 1 as a **symbolic identity, not a census**: `bp153_voltageFiber_eq_binomial_parity` (`:212`) states `bp148_voltageFiber N q = bp148_binomial N (bp153_qToP N q)` under the parity/range hypotheses, through `bp153_qToP_spec` (`:180`) and BP148's accepted `bp148_voltageFiber_eq_binomial`; the wrong-parity side is its own row (`:224`); `bp153_voltageFiber_neg` (`:237`) is the sign symmetry. Items 3/4 are `bp153_Q_parity` (`:161`, `Q ≡ N mod 2`), `bp153_Q_compl` (`:148`, `Q(complement) = −Q`), and three closed-numeral witnesses (`:301`, `:307`, `:313`) plus `:319`.

**Item 2 is `PARTIAL` and the file says so before anyone else can.** The brief asked for a **first-passage** count to `+k`; what exists is `bp153_walk_nonneg_iff_compl_nonpos` (`:272`) — the `k = 0` symmetry, `(∀ j ≤ N, 0 ≤ Q w j) ↔ (∀ j ≤ N, Q (¬w) j ≤ 0)` — and no first-passage law. Verdict `PASS` overall, **`PARTIAL` on item 2**, and nobody may cite this module for ballot/first-passage structure it does not contain.

**The `CONFLICT REPORT` is the load-bearing part.** `:75`–`:84`: the brief wrote the fiber index as `(N + q)/2`; the accepted `BP144` convention is `bp144_Q_eq_popcount : bp143_Q w N = N − 2·popcount` (`BP144…:161`–`:162`), whose inverse is `p = (N − q)/2`, and `bp153_qToP` (`:172`–`:173`) is defined **exactly** that way — `(((N : Int) - q) / 2).toNat`. Had the lane followed the brief, the binomial identity would have been applied at the wrong end of the row and either failed or, worse, been "repaired" by weakening the statement. This is the eleventh brief correction of the round and the only one whose failure mode is a **false theorem**.

**LICENSES** — a symbolic fiber–binomial identity on a retired front; the exact parity and complement symmetry of the re-encoded signal; three inhabited extreme/interior points; and a **worked example of refusing a brief**.

**DOES NOT LICENSE** — ballot/first-passage counts (item 2); any `o(N)` or sublinear bound; any midpoint word; any highway statement; **and not a revival of B′**. `bp153_front_bprime_still_retired` (`:292`–`:295`) asserts exactly the two positive laws and nothing negative, because "no asymptotic claim" cannot be a Lean theorem — the retirement stays prose, as it must.

**AXIOM PROFILE** — `[]` **3** · `[propext]` **2** · `[propext, Quot.sound]` **9** · `choice` **0** · `sorryAx` **0** · 14 rows, `3+2+9 = 14`.

### L7 `[A316]` — width 10's first cell is **symbolically identical to width 5**, and the only width-10-only number is a **prediction** (366 ls · `28cf49d098cd` · `[L]` 2 s)

**PROVED (`[K]`, 4 axiom-free, `choice` 0).** `a316_cutFreeBelowDec_10_eq_5 (w : a296_Word 10) : a296_cutFreeBelowDec 10 w = a296_cutFreeBelowDec 5 w` (`:230`–`:231`). I read the proof: it unfolds the predicate and kills the seven extra widths **one at a time** — odd `k ∈ {5,7,9}` via `a316_prefixMatchedDec_odd_false` (`:161`), even `k ∈ {6,8}` via `a316_prefixMatchedDec_width_k_false` (`:183`) — then `simp` with `List.range 10 = [0…9]` and `List.range 5 = [0…4]`. `a316_only_2_and_4_live` (`:203`) states the resulting collapse, and `a316_cutFree10_L10_count : (a296_cutFreeList 10 10).length = 688` (`:244`–`:251`) follows by `List.countP_congr` — **no chunked `decide` census anywhere**, so the `Round147` failure mode is avoided rather than repeated.

**Arithmetic, checked by me:** `64 · 688 = 44,032 = 43 · 1,024`, so `a316_cutFree10_L10_density_eq` (`:258`) and the `Nat` bound (`:264`) are literally true, and `688/1024 = 43/64` is the **width-5 `L = 10`** value. The collapse is *why* they coincide; the file says so instead of presenting a coincidence as a law.

**The genuinely width-10-only quantity is a threshold, and it is proved:** `a316_prefixMatchedDec_width8_false` for all `L < 16` (`:171`) plus `a316_width8_live_at_16 : ∃ w : a296_Word 16, a296_prefixMatchedDec 8 w = true` (`:301`, **axiom-free**, explicit 16-bit vector). So **`k = 8` first lives at `L = 16`** — an obstruction number the campaign did not have.

**LICENSES** — the `(n, L) = (10, 10)` cell as a **theorem about the predicate** (so it transfers to any counting of the same words); the `k = 8` threshold at `L = 16`; and a method result: the width-10 census at `L = 10` **shares nothing** with width 8 except through the width-5 degenerate case.

**DOES NOT LICENSE** — `|cutFree 10 16| = 39340`. That is `a316_cutFree10_L16_first_cell` (`:317`–`:318`), a bare `def : Prop`, **never asserted, never printed**, and its docstring says `2^16` words is out of reach under the ≤ 8-word budget (8192 chunks) and that the value comes from `/tmp/a316_probe.py` (`:311`–`:316`). It enters **no total** in this document, and §7 records that I did not re-derive it. Also not licensed: any transfer matrix or doubling law from width 5/8; any `n ≠ 10` claim; any `L > 10` census; any trajectory/subshift conclusion.

**AXIOM PROFILE** — `[]` **4** · `[propext]` **2** · `[propext, Quot.sound]` **15** · `choice` **0** · `sorryAx` **0** · 21 rows, `4+2+15 = 21`; all 21 printed names are `theorem`s (`grep -c '^theorem'` = 21), so "zero non-theorem rows printed" is measured, not asserted.

### L8 `[A315]` — the `n = 8` census is a **first-order recurrence with three corrections** (465 ls · `00f32294cac0` · `[L]` 6 s)

**PROVED (`[K]`, 9 axiom-free, `choice` 0, and **no `def : Prop` in the file at all**).** The law, for **every** `L`: `a315_recurrence_law : a315_census (L+1) = 2 · a315_census L − a315_correction L` (`:283`), with `a315_correction` (`:85`–`:87`) equal to **4 at `L = 3`**, **20 at `L = 7`**, **176 at `L = 11`**, `0` otherwise — each pinned by its own axiom-free `decide` (`:325`, `:327`, `:329`). For `L ≥ 12` the doubling is **symbolic** (`a315_doubling_ge12`, `:213`, from `a315_countP_double_ge12`, `:189`); for `L < 12` it is the finite ladder with `a315_census_0…12` (`:221`–`:275`), each `decide` leaf at ≤ 64 words (`:240`, `:243`–`:252`). `a315_rec_eq_census : ∀ L, a315_rec L = a315_census L` (`:314`) closes the recurrence onto the **census definition** `a315_census L := (a296_cutFreeList 8 L).length` (`:80`).

**LICENSES** — one law that **reproduces 172 / 688 / 2576** (`a315_validation_three_points`, `:347`–`:352`) instead of three censuses; the **deficit** identity `a315_deficit_176 : a315_census 12 = 2·a315_census 11 − 176` (`:354`), which is the correction `176` written as the step it is; and a kernel **reconciliation of `A310`'s docstring-versus-name dispute** — the correction sits at `L = 11`, i.e. on the step into `L = 12`, so "breaks at `L = 12`" and "breaks on the step 11 → 12" are the same fact. That is now a theorem, not a docstring (§3, and §6 PC4 for what it does *not* settle).

**`5152 / 10304` — the honest status, stated three ways because the record states it two ways.** `a315_rec_13` (`:360`) and `a315_rec_14` (`:363`) are `decide` evaluations of the closed recurrence; `a315_census_13` (`:366`) and `a315_census_14` (`:370`) are **the same values transported onto the census** through `a315_rec_eq_census`. So these are **kernel theorems about `(a296_cutFreeList 8 13).length`**, not merely predictions — and the external check F9 is running is a **cross-check of the shared definitions**, not the thing that would make them true. §6 PC4.

**DOES NOT LICENSE** — `n ≠ 8`; `L > 14`; any asymptotic rate; any `C < 2` law; any two-sided SFT claim; trajectory or density-of-states statements; and **not** "the recurrence is wrong if F9 disagrees" — see §6 PC4, where that falsification clause is shown to be unfirable.

**AXIOM PROFILE** — `[]` **9** · `[propext]` **19** · `[propext, Quot.sound]` **14** · `choice` **0** · `sorryAx` **0** · 42 rows, `9+19+14 = 42`. The nine axiom-free rows are `a315_prefixMatchedDec_eq_decide`, the three corrections, `a315_rec_8/10/12/13/14` — i.e. the numerals a reader would want to attack are exactly the ones a reader can attack without any axiom.

### L9 `[GATE39]` — the audit tool **PASS**, run by me three times, and one quotation in the record that needs two modes (1,995 ls · `6bd9458866e9` · `[E]`)

`scripts/gate_round39.py` (1,995 lines, 90,426 B, md5 `6bd9458866e93e47168cbdd1991c5e68`) and `research/GATE_TOOL_ROUND39.md` (423 lines, 26,889 B, md5 `1f47d70219a8c7ac84df7e869b27ef8b`). Predecessor pin measured by the tool itself: `PREDECESSOR tool=scripts/gate_round38.py md5=faec9b9c67b4fbf1a9b5237747a5aa53 lines=2295 bytes=111919 PIN=yes (hashed, never imported and never executed)`.

**What I ran and what came back.**

```
$ python3 scripts/gate_round39.py --selftest
SELFTEST_PASS=31/31
SELFTEST_PASS_FORMAT numerator=31 denominator=31 = P+N = 19+12; denominator_is_len_of_controls=yes
SELFTEST_ROUND30_SHAPE=19/31 (the WRONG shape ... printed only so a reader can see it is a DIFFERENT string)
SELFTEST_CASES=31 POSITIVE=19 NEGATIVE=12 SKIPPED=0 DISTINCT_NAMES=31 P_NE_N=yes
SELFTEST_ENCODES_ARTIFACT=0   SELFTEST=OK
AST_AUDIT_ALLOWED subprocess=0 subprocess_run=0 os.system=0 eval=0 exec=0 compile=0

$ python3 scripts/gate_round39.py --quiet      →  GATE_VERDICT=PARTIAL_PRESENT   REAL EXIT = 1
SIGMA_TOTALS printed=278 theorem-rows=278 def-rows=0 def-Prop-rows=0 zero-axiom-rows=8 AXIOM-FREE-THEOREMS=8 choice-rows=15
AGGREGATE_PARTITION all_pass=0 partial=2 rejected=0 failed=0 missing=0 (modules=2 present=2)
```

**`SELFTEST_PASS=31/31` is the format fix, and the fix is that `P ≠ N`.** The round-30 defect was a `50/44` concatenation; here `P = 19 ≠ N = 12` **by construction**, the denominator is printed as `P+N`, and the wrong shape is printed beside it under its own name so the two strings cannot be confused. `SELFTEST_ENCODES_ARTIFACT=0` with `ARTIFACT_CHECK literal_expectation_cases=30/31` and two flip controls (`declaration_kind_def_to_theorem`, `axiom_set_made_nonempty`, `before=0 after=1` / `before=2 after=1` both `flipped=yes`) — those are controls that change the **counted object**, not a label.

**`subprocess=0` is measured, not claimed.** Both audit lines are all-zero, and the tool recomputes the line ruler from newline bytes rather than spending a process on `wc -l` (`PREDECESSOR` line prints `lines=2295` from bytes). Round 38 spent exactly one subprocess on `wc -l`; round 39 spends none. That is why I was willing to run it: **a tool that starts zero processes cannot compile a module, so running it is not "a Lean compile"** — and I say this because the lane's charter forbids compilation.

**LICENSES** — a reproducible `Σ` over an archive (`printed=278` = 158 + 120 = the two carried rows, with 8 = 1 + 7 axiom-free and 15 = R149's 15 `choice`), reached by a **second code path** from my hand audit; a `def`-row metric that separates `def : Prop` from `def : Nat`; and an executable `Σ`-exclusion rule.

**DOES NOT LICENSE** — any mathematics; and a **lane verdict** in the sense of "the tool agreed the lane proved something". It audits bytes. It also does **not** license the record's quotation of it: the two `PARTIAL UNPRINTED_DEF_PROP=[…]` strings appear in the **default batch** mode, not in `--quiet` (§6 PC1), and `--quiet` prints `flags=0` beside `verdict=PASS_PARTIAL` because `flags=` counts `rec["flags"]`, not `rec["soft"]` (`:899` builds the soft string; `:1790`–`:1794` prints the flag count under quiet).

### L10 `[F11]` — the artefact register that found the retraction, and four of its findings re-verified (349 ls · `544914f3941b` · `[E]`)

`research/DAYTONA_RT5090_SYNTHESIS.md` (349 lines, 37,670 B, md5 `544914f3941b15b09481e7077c49b4ab`), `TIER: EVIDENCE` at `:3`. Its agreement matrix is **6 `MATCH` · 1 `DISAGREE` · 7 `NOT-COMPARABLE` = 14 rows** (`:107`). I re-verified four of its claims from the primary files, and all four hold:

| claim (F11) | what I opened | verdict |
| :--- | :--- | :-: |
| `BP143…:171` calls `(2,−2)` "the one the Daytona SAT box fixes" | `research/BP143_CONSISTENCY_CENSUS_ROUND24.md:171` says it; `research/daytona-2026-12-08/SUMMARY.md:75` says `drift v = (-2,-2)` | **TRUE** (prose errata; no count moves) |
| five sweep stages all `1024×1024` | `SUMMARY.md:118`–`:120`: `R=32, 50, 64` are **512×512**; only `R=80, 100` are 1024 | **TRUE, record wrong** |
| `T_entry` median `9,977` quoted as measured | `SUMMARY.md:404` (defect `D8`): "consistent but unverified … cannot be re-derived from bucket counts alone" | **TRUE, unsupported** |
| `P96` GPU "ran to completion" | `sat-logs/P96_parafrost.out` = **51 B**, `P96_cadical.out` = **0 B** (`ls -l`) | **TRUE, false** |

**LICENSES** — an artefact register with a **snapshot warning** that travels with every quote (the archive's newest file, `SUMMARY.md` 35,440 B, is 1,396 B newer than the 34,044 B state the R23 audit saw, `:21`–`:22`), and the **one** thing this campaign needed most: a cross-read between the R21-era SAT prose and the R23-era Daytona prose, which is what produced the retraction (§1 L12).

**DOES NOT LICENSE** — a single new Daytona measurement (there are none, §5); a Lean/F9 verdict on any row (7 of 14 rows are `NOT-COMPARABLE` by configuration class or period range); and any upgrade of `TIER: EVIDENCE` to theorem.

### L11 `[A314]` — **`REJECTED`**: 25 errors, **22 kernel OOMs**, one `le_rfl`, and a printed-axiom count that hides all of it (418 ls on disk · `[P]` on the gated md5)

**This row is round 40's verdict about a round-39 lane, and I file it that way.** `research/gate-logs-2026-12-10-round39/gate_A314.log:1` is `# LEAD-GATE A314CutFreeEightThirteen 2026-12-10T20:50:41+08:00 lean -M1536 -DwarningAsError=true` — the first log in the campaign to carry its own provenance header. `:2` is `EXIT=1 wall=12s`. Measured from the log myself: **25** error lines, **22** of them `(kernel) excessive memory consumption detected` (first at `:196:8`, last at `:367:8`), **1** `A314…:220:8: error(lean.unknownIdentifier): Unknown identifier `le_rfl``, and the remaining two are `:125:4 No goals to be solved` and `:132:2 Tactic constructor failed`. **0** warning lines, so `-DwarningAsError=true` held.

**The bytes.** The log is *about* a **421-line / 19,571 B / md5 `444a11db05cf0f80b82a799b68f96714`** snapshot (record `:8195`). The path now holds **418 lines / 19,541 B / md5 `5012fca9d73d560084bb5d6dad67e642` / mtime `20:51:51.840`** — i.e. the lane rewrote the file **71 seconds after the gate ran**, and `grep -rn '444a11db…' .` finds the digest only in the sentence asserting it. There is **no `.olean`** (`ls scratch-codex/persist-a-width/A314*` → the `.lean` only). So: verdict `[R]` about a snapshot that is `[P]` in this pass; the current bytes are **ungated**, and round 40 says so rather than letting a late arrival inherit a verdict (`:8209`).

**What the axiom block proves, measured, and this is the part worth carrying.** The log reaches **26 of 26** attempted `#print axioms` rows — and **0 of the 26 is axiom-free** (`grep -c 'does not depend'` = 0). Of those 26 rows: **7** carry `sorryAx`; **17** carry their **own name as an axiom** (Lean's error recovery axiomatizes a declaration whose proof failed — e.g. `a314_deficit_doubling` "depends on axioms: [propext, a314_deficit_doubling]"); that is the `16` single-line plus `1` folded across a line break; **2** carry both; **4** carry only `propext`/`Quot.sound`/`choice` and still are not axiom-free. So a green "26/26 printed" is exactly the shape that would let a rejected module look gated, and the record names that trap (`:8200`: "which is exactly why a printed-axiom count is **not** a gate on its own").

**LICENSES** — a `NULL`-adjacent negative with a mechanism: the 22 OOM hits sit on the commands that rewrite through `A310`'s **2576-word** kernel list, i.e. the checked term is the enumerated list, not the mathematics. It licenses the campaign's own rule (≤ 8-word `decide` leaves, and *never* `rw` through a 2576-element list), and it licenses a **dispatch**: the same target re-issued as `A317` with a symbolic route (`:8218`).

**DOES NOT LICENSE** — anything about `|cutFree 8 13|`. The file's *ideas* — append-invariance and the inclusion–exclusion `400 − 144 − 144 + 64 = 176` — are, as ideas, the right ones; the file's **bytes** prove nothing: `a314_cutFree8_L13 : (a296_cutFreeList 8 13).length = 5152` (`:193`) is one of the 17 self-axiomatized rows. Also not licensed: any inference from the rejection to the *lane*, and any inference from the ungated 20:51 rewrite to the gated 20:47 bytes.

**AXIOM PROFILE** — 26 rows · `[]` **0** · `sorryAx` **7** · self-named axiom **17** (2 overlap) · `choice` present in 2 rows · no `.olean`.

### L12 `[RETR]` — the record's own sentence is **false for 6 of 13**, and false against a ledger written two days earlier

**This is an integrity retraction and §6 does not soften it; it is listed here as a row because it is the round's most consequential output.** The sentence is `research/CAMPAIGN_STATE.md:2718`: "**ALL 13 complete-box diagonal-drift periods `P = 14, 16, ..., 38` certified `s VERIFIED UNSAT` by `cake_lpr`** (replacing `PeriodicNative/*` `P = 14..36` `native_decide` leaves + extending to `P = 38`!)". It now carries an inline `⚠ RETRACTED IN ROUND 39` marker (`:2718`, same line).

I verified from the primaries, not from F11:
`/root/sat-m1/m1_cert_ledger.md` — `P = 14, 16, 18, 20, 22, 24, 26` → **`VERIFIED`** (`:43`–`:49`, LRAT column populated, 477.6 KiB … 18.5 MiB); `P = 28, 30, 32, 34, 36, 38` → **`FAILED`** (`:50`–`:55`, LRAT column `-`, `checker_exit 1`). Its generator block fixes the drift: "`periodic_sat.py` (drift fixed to `(−2,−2)`, `--free-start --plain`)" (`:14`). The pipeline's own tail agrees twice: `/root/sat-m1/m1_14_38.log` ends `VERIFIED : 14 16 18 20 22 24 26` / `NOT VERIFIED: 28 30 32 34 36 38`, timestamped `12:29:37`, campaign `finished in 24m42s`.

**The second, independent reason the parenthetical is false — and the ledger forbids it in its own words.** `:2718` claims to *replace* `PeriodicNative/*` `native_decide` leaves. The ledger's "What each row certifies — and what it does not" says a `VERIFIED` row "does **not** imply `¬ ConsistentWord P w` (the Lean predicate of `PeriodicWordCore.lean`), hence it is **not** a proof of `no_periodic_tail` for that period" (`:19`–`:22`), restricts the result to one drift class (`:33`–`:34`), and closes: *"Never write \"no period ≤ 48 occurs (certified)\" from this table"* (`:37`). A box-relative diagonal-drift SAT refutation **cannot substitute** for a Lean statement about `ConsistentWord`. So the claim is unsupported for **all 13**, not only the 6 that failed.

**Mitigation, checked, and it is the good news: no Lean module was ever built on it.** `PeriodicNative/` holds **5,512** entries, of which **5,484** `.lean` files still contain `native_decide` (measured: `grep -rl native_decide PeriodicNative/ | wc -l` = 5,484); there is **no** `All38.lean` (`ls PeriodicNative | grep -i all38` empty); and `grep -rl 'sat-m1\|cake\|lrat' PeriodicNative/` returns **nothing**. **No `native_decide` leaf was replaced**, so there is **no trust-base hole** — only a false sentence. Independently: `find /root/sat-m1 -name '*.lrat' -o -name '*.lpr'` finds **3** files, and all three are tool/smoke examples (`work/smoke/php32.lrat`, `tools/cake_lpr-…/comproof/lrat/proof-1.lrat`, `tools/cake_lpr-…/example.lpr`) — **none** for the `P = 14…38` runs. So not even the 7 `VERIFIED` rows are independently certifiable from this disk; they rest on the ledger's own table.

**LICENSES** — exactly one corrected sentence, and it is the only one a release body may use: **`P = 14, 16, 18, 20, 22, 24, 26` are UNSAT inside the stated complete box at diagonal drift `(−2,−2)`, verified by `cake_lpr`; `P = 28, 30, 32, 34, 36, 38` are UNVERIFIED (checker killed, no LRAT); and no row licenses any period exclusion.** It also licenses a **process** finding: the same record graded the same class of evidence honestly in its R23+ Daytona prose (`:416`, `:635`, `:903`, `:1135`, `:1198`, `:1397`, `:1883` all state "no LRAT/LPR anywhere") and inflated it in one R21-era line, and **18 rounds passed because nobody cross-read two sections of one file**.

**DOES NOT LICENSE** — any period exclusion at any `P`; any `no_periodic_tail` claim; any statement about drifts other than `(−2,−2)`; any statement about orbits leaving the box; **and not a general distrust of the Daytona numbers**, which are graded correctly where F11 re-checked them (§1 L10). The retraction is **one site**, and its scope is the `.14` SAT fleet, not the box.

### 1.13 The twelve pairs, in one table

| lane | LICENSES (cite) | DOES NOT LICENSE (cite) |
| :--- | :--- | :--- |
| `[S116]` | necessity bundle over the **real** predicate (`:93`); **odd residues empty** (`:108`, `:116`, `:125`, `:136`); criterion refuted (`:151`); both sides inhabited (`:160`, `:167`) | sufficiency anywhere; `survivorComplete`/`ConsistentWord`; **the word "new" for the emptiness** (`S108…:165` already had it); highway/period claims |
| `[CI107]` | 12 class lemmas (`:342`…`:815`); `a107/b107/m107/cap107` (`:85`–`:93`); potential (`:146`); count = 12 as **counting** (`:335`) | **family 21 in the ledger**; the 3 bare Props (`:863`, `:874`, `:885`); a cover; no-drift; the sharp excess; completeness |
| `[CI106]` | 108 witnesses = 36 × {4,5,6}; **failure set empty**; 6 symbolic uniform lemmas (`:754`…`:835`) with `m106_even` at `:756`…`:837`; band-1 count 36 (`:303`) | band-1 **truth**; family 18 in the ledger (`ci106_enters_no_ledger`); bands 2/3; `min_t` minimality; `L = 17t−1` **below `t = 3`** |
| `[R150]` | four Props = **one**, by `rfl` (`:124`); N = 11 confinement (`:260`); N = 10 by **import** (`:210`); the one finite input named (`:314`) with its implication (`:320`) | the corridor; unconditional N = 11/12; a global rank cap; `undMult ≤ 2` from `rUsedUpTo ≤ 1`; "independent proof" of `r150_corridor_conditional` |
| `[CI108]` | 22 + 44 = 66 by `decide`, axiom-free (`:662`–`:664`); 132 witnesses; parity trap 134/0; `2q+2 / 4q+4` at q = 10 | family 20 in the ledger; `t ≥ 6`; bands 2/3; BFS-cross-check; completeness; the brief's **q = 8** split |
| `[BP153]` | fiber = binomial at `p = (N−q)/2` (`:212`, `:172`); `Q ≡ N mod 2` (`:161`); `Q(complement) = −Q` (`:148`); 3 witnesses | **item 2 first-passage** (`:272` is `k = 0` only); `o(N)`; midpoint word; highway; **revival of B′** |
| `[A316]` | width-10 ≡ width-5 decision (`:230`); `688` symbolically (`:244`); `43/64` (`:258`); **`k = 8` first lives at `L = 16`** (`:171`, `:301`) | **`|cutFree 10 16| = 39340`** (`:317`, bare, probe-valued); any transfer matrix; `n ≠ 10`; `L > 10`; subshift claims |
| `[A315]` | recurrence for all `L` (`:283`); corrections `4/20/176` (`:325`–`:329`); 172/688/2576 from one law (`:347`); deficit identity (`:354`); `5152/10304` as **census** theorems (`:366`, `:370`) | `n ≠ 8`; `L > 14`; asymptotics; `C < 2`; SFT language; **"void if F9 disagrees"** (§6 PC4) |
| `[GATE39]` | `Σ` over an archive by a second code path (278/8/15); `SELFTEST_PASS=31/31` with `P ≠ N`; `subprocess=0`; `def`-row axis | any mathematics; any "the lane proved it" reading; **the `PARTIAL` strings under `--quiet`** (§6 PC1) |
| `[F11]` | an artefact register with a snapshot warning; 4 findings re-verified; the cross-read that produced the retraction | one new Daytona measurement; a Lean/F9 verdict on any row; theorem status |
| `[A314]` | a **mechanism** (22 OOMs on rewrites through a 2576-word list); the `le_rfl` environment fact; `26/26 printed with 0 axiom-free` as a gate lesson | **anything about `|cutFree 8 13|`**; any theorem in the file (17 self-axiomatized, 7 `sorryAx`); the ungated 20:51 rewrite |
| `[RETR]` | the corrected sentence (7 box-relative UNSAT, 6 UNVERIFIED, no period exclusion, no leaf replaced) | any period exclusion; any drift other than `(−2,−2)`; `¬ ConsistentWord`; distrust of the Daytona rows graded in §1 L10 |

### 1.14 Verbatim signatures

```
[S116]  theorem s116_necessity_bundle (P : Nat) (w : Nat → Bool)
            (h : S87.candidateGeom P w = true) :
            (P % 4 = 0 → s100_countTrue w P % 2 = 0) ∧
            (P % 4 = 2 → s100_countTrue w P % 2 = 1)                        --  :93
        theorem s116_no_residue1_word :
            ¬ (∃ (P : Nat) (w : Nat → Bool), P % 4 = 1 ∧ S87.candidateGeom P w = true)  -- :125
        theorem s116_not_a_criterion :
            ¬ (∀ (P) (w), P % 4 = 0 → s100_countTrue w P % 2 = 0 → S87.candidateGeom P w = true) -- :151
[CI107] theorem pred107_clause_count :
            eastClauseCount107 + northClauseCount107 + westClauseCount107
              + southClauseCount107 = 12                                  --  :335  (0 axioms, `decide`)
        def  caseI107_step_open : Prop := ∀ {t L d c}, …                    --  :863  (BARE, never asserted)
        def  caseI107_no_drift_open : Prop := …                             --  :874  (BARE)
        def  caseI107_q11_full_linear_excess_open : Prop := …               --  :885  (BARE)
[CI106] theorem ci106_E_b1_r8_uniform (t : Int) (ht : 4 ≤ t) :
            clauseE_b1_r8 t (17 * t - 1) = true                            --  :771  (m106_even at :773)
        theorem ci106_S_b1_r8_uniform (t : Int) (ht : 4 ≤ t) :
            clauseS_b1_r8 t (17 * t - 2) = true                            --  :835  (m106_even at :837)
        theorem ci106_band1_count_eq : ci106_band1_count = 36               --  :303  (0 axioms)
[R150]  theorem r150_corridor_global_open_eq_r137 :
            corridor_global_open = LangtonsAnt.Round137.r137_unicyclic_revisit_le_one_open  -- :124 (rfl)
        theorem r150_N11_counterexample_confines (s : State)
            (hr11 : rUsedUpTo s 11 ≤ 1) (hrev11 : 2 ≤ revisitCount s 11) :
            rUsedUpTo s 10 = 1 ∧ revisitCount s 10 = 1 ∧ rUsedUpTo s 11 = 1 ∧
            revisitCount s 11 = 2 ∧ VupTo s 11 = VupTo s 10 ∧ EupTo s 11 = EupTo s 10 ∧
            firstEdgeAt s 10 = false ∧ freshLand s 10 = false               --  :260
        def  r150_N11_step_obstruction_open : Prop := ∀ (s : State), …      --  :314  (BARE)
[CI108] theorem ci108_band0_count_eq : ci108_band0_count = 22              --  :662  (0 axioms)
        theorem ci108_band1_count_eq : ci108_band1_count = 44              --  :663  (0 axioms)
        theorem caseI108_clause_count_eq : caseI108_clause_count = 66      --  :664  (0 axioms)
[BP153] def  bp153_qToP (N : Nat) (q : Int) : Nat := (((N : Int) - q) / 2).toNat   -- :172
        theorem bp153_voltageFiber_eq_binomial_parity (N : Nat) (q : Int) : … -- :212
        theorem bp153_walk_nonneg_iff_compl_nonpos (w) (N) :
            (∀ j, j ≤ N → 0 ≤ bp143_Q w j) ↔ (∀ j, j ≤ N → bp143_Q (fun i => !(w i)) j ≤ 0) -- :272
[A316]  theorem a316_cutFreeBelowDec_10_eq_5 (w : a296_Word 10) :
            a296_cutFreeBelowDec 10 w = a296_cutFreeBelowDec 5 w           --  :230
        theorem a316_width8_live_at_16 : ∃ w : a296_Word 16, a296_prefixMatchedDec 8 w = true -- :301
        def  a316_cutFree10_L16_first_cell : Prop := (a296_cutFreeList 10 16).length = 39340  -- :317 (BARE)
[A315]  def  a315_correction (L : Nat) : Nat :=
            if L = 3 then 4 else if L = 7 then 20 else if L = 11 then 176 else 0   -- :85
        theorem a315_recurrence_law (L : Nat) :
            a315_census (L + 1) = 2 * a315_census L - a315_correction L     --  :283
        theorem a315_rec_eq_census : ∀ (L : Nat), a315_rec L = a315_census L--  :314
        theorem a315_census_13 : a315_census 13 = 5152                     --  :366
[A314]  theorem a314_cutFree8_L13 : (a296_cutFreeList 8 13).length = 5152 := by   -- :193
          rw [a314_cutFreeList8_succ_eq]; …                                                ^ SELF-AXIOMATIZED
```

---

## 2. Per-lane: the dispatch ledger, checked additively

### 2.1 Fourteen dispatched, thirteen settled, one still running

Round 39 dispatched **14** lanes (10 initial + 4 top-up, `:7919`–`:7930`, `:8002`–`:8008`). The record's running tallies are internally consistent and end at "12 rows gated, 2 running" (`:8180`). Measured against artifacts this pass, the outcome partition is:

| # | lane | outcome | evidence |
| -: | :--- | :--- | :--- |
| 1 | P1 `A314` | **`REJECTED`** (round-40 gate) | `gate_A314.log:2` `EXIT=1`, 25 errors / 22 OOM / 1 `le_rfl` |
| 2 | P2 `BP153` v1 | **`NULL`** — zero bytes | record `:7996`–`:8000`; no file existed, re-dispatched |
| 3 | P3 `Round150` | `PASS` 19/19 | `gate_Round150.log` |
| 4 | P4 `S116` | `PASS` 8/8 | `gate_S116.log` |
| 5 | P5 `CaseI106` | `PASS` 125/125 | `gate_CaseI106.log` |
| 6 | P6 `CaseI107` | `PASS` 39/39 | `gate_CaseI107.log` |
| 7 | P7 `A315` | `PASS` 42/42 | `gate_A315.log` |
| 8 | F8 `gate_round39` | `PASS` (tool) | run by me 3× |
| 9 | F9 `fam_census_round39` | **running, no report** | script `fc2593d1f68f` / 101,027 B / mtime `20:53:32`; `research/F9_ROUND39.md` absent |
| 10 | F10 (this lane) | delivered, issues no verdicts | this file; `[D11]` |
| 11 | P2r `BP153` retry | `PASS` 14/14, `PARTIAL` on item 2 | `gate_BP153.log` |
| 12 | P8 `A316` | `PASS` 21/21 | `gate_A316.log` |
| 13 | P9 `CaseI108` | `PASS` 152/152 | `gate_CaseI108.log` |
| 14 | F11 `DAYTONA_RT5090_SYNTHESIS` | `PASS` (evidence note) | `research/DAYTONA_RT5090_SYNTHESIS.md` |

`14 = 8 PASS-Lean + 1 PASS-tool + 1 PASS-evidence + 1 delivered-paper + 1 NULL + 1 REJECTED + 1 running` → `8+1+1+1+1+1+1 = 14` ✓. **Carried rows are a different domain**: `Round149` (158/158) and `CaseI105` (120/120) were gated `PASS` in round 39 but **dispatched in round 38**, so they are `Σ(2 carried)` and never enter a round-39 numerator. The record states this convention at `:8040` and it is the reason **0/14** and **2 carried** never get added.

### 2.2 Where the record's own arithmetic can be checked, and one place it now needs a footnote

`:8058`, `:8074`, `:8092`, `:8125`, `:8141`, `:8159`, `:8180` each print a running `14 − settled − 1 null` and each reconciles: `14−5−1 = 8`, `14−6−1 = 7`, `14−7−1 = 6`, `14−8−1 = 5`, `14−9−1 = 4`, `14−10−1 = 3`, `14−11−1 = 2`. Seven consecutive tallies, all internally consistent — the C5/C6 class of defect (a count contradicting its own parenthetical) does **not** recur in round 39's gate tally. The footnote it needs: `A314` settles in the **next** round as `REJECTED`, so the sequence's last term is not "2 running" but "**1 running (F9) + 1 rejected**"; that is round 40's line (`:8195`–`:8212`) and I do not back-date it into §1's round-39 domain.

### 2.3 F9 — the one producer whose bytes are still moving

`scripts/fam_census_round39.py` exists at **101,027 B / md5 `fc2593d1f68f9802a49940b8f19e946c` / mtime `20:53:32`**, and `research/F9_ROUND39.md` **does not exist**. Round 40 recorded `99,604 B` at `20:51` (`:8186`); the file grew **1,423 B** between that sentence and this pass, and the round-40 record already says F9 "has not delivered and is counted nowhere". So: **`[F9R39]` is `[N]` for reporting purposes**, its `5152/10304` adjudication is **PENDING**, and — see §6 PC4 — "pending" no longer means what the record thinks it means, because `A315` proves those values against the census definition in the kernel.

---

## 3. Method rules, stated so the next round can apply them mechanically

1. **A gate is about bytes, and the bytes must be nameable at read time.** An md5 that exists only inside the sentence asserting it is `[P]` (§0.3.2, §6 PC5). New rule, effective here: a gate log must record the source md5 **and** whether that md5 is still reachable; `A314`'s log names no md5 at all, so the attribution rests on the record's prose.
2. **A printed-axiom count is not a gate.** `A314` printed **26 of 26** rows with **0** axiom-free and **17** self-axiomatized. The correct reading of a print block is per-row axiom **sets**, never a count.
3. **`decide` leaves: ≤ 8 words.** The measured cost curve is now four points, all from logs: `A310` 64-word chunks ≈ 190 s `[转述]`; `Round147` 32-word chunks → **100 consecutive OOMs** (`:7740`); `Round149` 8-word × 128 → **1,350 s** and `PASS`; `A314` `rw`-through-2576-list → **22 OOMs in 12 s**. The rule that survives all four: **cap the reduced term, not the chunk**.
4. **`le_rfl` does not exist in this toolchain.** Measured at `A314:220:8` (`Unknown identifier`), re-reproduced by the Lead with a two-line probe (`:8204`). `Nat.le_refl` exists. This belongs in every Lean brief, and it is the kind of environment fact that costs a whole lane if unwritten.
5. **`Σ` only over same-pass measurements, with the domain in the cell and the measurement beside the number.** Three Σs in this document, three domains: `Σ(8)` 420/40/28, `Σ(2 carried)` 278/8/15, `Σ(10 of 10)` 698/48/43. A fourth Σ would be a lie about provenance: the `choice` ledger's round-37 total (16) and `Round149`'s 15 cannot be re-measured here because round 37's logs are outside this pass.
6. **The three-class `def : Prop` rule** (round 39's arbitration, `:8021`–`:8032`, adopted): (a) nullary `def : Prop` documented OPEN ⇒ `DECLARED_OBLIGATION`, **never degrades a verdict**; (b) a printed name with no declaration, or an obligation asserted anywhere ⇒ real defect; (c) parameterised `def … : Prop` ⇒ `PREDICATE`, excluded from the partial class. Applied: `[CI106]`'s `ci106Band1Holds` and `[CI108]`'s two `…Holds` are (c); `[R150]`'s two and `[CI108]`'s three are (a); `[A316]`'s `a316_cutFree10_L16_first_cell` is (a) and **also** a `PREDICTION`.
7. **Measurement class in every row.** Theorem / EVIDENCE / PREDICTION / UNVERIFIED are printed, not implied: `39340` is PREDICTION; F11's rows are EVIDENCE; the Daytona mtimes are measurements; `444a11db` is UNVERIFIED; `t = 3` in §6 PC3 is **EVIDENCE I re-derived**, not a theorem in any file.
8. **A `PARTIAL` sub-item is not a verdict change.** `[BP153]` is `PASS` with `PARTIAL` on item 2, because the module is honest about the gap and the gap is named. The record's ruling on `PASS_PARTIAL` (`:8021`ff., that "has an open obligation" cannot imply "failed") is correct and I adopt it *and* its precision defect: the tool counts a **predicate** as an obligation, so `flags` is not a defect list.
9. **Error recovery fabricates axioms, and the fabrication is visible.** A failed Lean declaration can reappear in `#print axioms` as its **own name**. Any lane whose print block contains a self-named axiom has proved **nothing**, whatever the row count says. This is a new, cheap, mechanical check and it is the single most reusable finding of round 39.
10. **Two sections of one file can disagree for eighteen rounds.** The retraction exists because one R21-era sentence and one R23-era section were never cross-read. A release pass must diff **within** the record, not only against artifacts.

---

## 4. Route ledger, per front

| front | what moved in round 39 | what it cost | what is still open, in one line |
| :--- | :--- | :--- | :--- |
| **A — width / `cutFree`** | `n = 10` has a **first cell** (`[A316]`: the `(10,10)` decision **is** the width-5 decision, `688`, `43/64`), a **threshold** (`k = 8` first lives at `L = 16`), and one **PREDICTION** (`39340`); `n = 8` becomes a **recurrence with exactly three corrections** (`[A315]`), reproducing `172/688/2576` from one law and reaching `5152/10304` on the census; `A314`'s symbolic route **died at the gate** (22 OOMs) | 2 s + 6 s of Lead compile; one rejected module; one live producer (F9) | **no `n = 10` range theorem** (a point only), **no `n ≠ 8/10`**, and `39340` is unproved |
| **B — candidate geometry** | odd residues `P % 4 = 1, 3` are **EMPTY** on the real predicate; necessity bundled with both sides inhabited; the criterion question closed **negatively** | 1 s; 8 rows, 0 axiom-free by construction | **no sufficiency anywhere**; front B **relocated, not closed** |
| **B′ — voltage walk** | fiber = **binomial** at `p = (N−q)/2`, symbolically; `Q ≡ N mod 2`; `Q(¬w) = −Q`; **first-passage item delivered short** | 1 s + one `NULL` dispatch | **item 2 (ballot/first passage)**; B′ **retired** and unenlarged |
| **C — corridor** | the four named open Props across `Round136/137/149/150` are **ONE**, by `rfl`; N = 11 counterexamples **pinned to one shape**; the N = 11 cell reduced to **one finite input** | 1 s, **no `decide`** | **`corridor_global_open`** and **`r150_N11_step_obstruction_open`** — two bare Props, one Prop's worth of mathematics; `undMult ≤ 2` not implied |
| **D — family ladder** | **21** gets a prefix (12 class lemmas, 39/39); **18** band-1 inhabitation is **total at `t = 4,5,6`** (failure set empty); **20** gets a 66-clause / 152-row table whose split matches `2q+2 / 4q+4` | 11 s + 3 s + 4 s; 316 rows | **families admitted to the ledger this round: 0.** Three families advanced, none proved; bands 2/3 absent everywhere; nothing BFS-cross-checked |
| **E — SAT / periods** | **a retraction**: 7 of 13 box-relative `VERIFIED`, 6 `FAILED`, **no leaf replaced**, **no period exclusion licensed** | 0 new measurements | `P = 28…38` **UNVERIFIED**; the 7 `VERIFIED` rows uncertifiable from disk (3 `.lrat`/`.lpr` files, all smoke/tool) |
| **tool / audit** | `gate_round39` `PASS` with `SELFTEST_PASS=31/31`, `subprocess=0`, `Σ` by a second path; the three-class obligation rule decided | 3 tool runs (mine) | the `--quiet`/batch attribution (§6 PC1) and the `flags`/`soft` conflation |
| **paper** | this file: 12 pairs, 1 rejection filed at the right round, 1 retraction carried, 7 prose corrections | — | §7's list, and F9's `5152/10304/39340` adjudication |

**The one-sentence state of the campaign after round 39**, usable in a release body: *four fronts each ended the round with exactly one named open obligation and no new admitted theorem about the ant — `corridor_global_open` (C), `r150_N11_step_obstruction_open` (C), the three family-`D` `step`/`no_drift`/`excess` Props, and `a316_cutFree10_L16_first_cell` (A) — while the only front that came **down** in size is the number of names for Front C's single gate, from four to one.*

---

## 5. Daytona RTX 5090 — a **paused instrument**, and the ninth round with no new data

Nothing under `research/daytona-2026-12-08/` is newer than **`2026-12-09 23:01:51.396 +0800`** (`SUMMARY.md`). Verified, not recalled:

```
$ ls -la --time-style=full-iso research/daytona-2026-12-08/
-rw-r--r-- 1 root root 45591 2026-12-09 22:56:32.221089811 +0800 DAYTONA_CROSSCHECK_ROUND23.md
-rw-r--r-- 1 root root 35440 2026-12-09 23:01:51.396044860 +0800 SUMMARY.md
-rw-r--r-- 1 root root    21 2026-12-08 23:45 DAYTONA_SHUTDOWN_DONE.txt
$ find research/daytona-2026-12-08 -newermt '2026-12-09 23:01:52'      →  (empty)
```

So the box is a **paused instrument**: no artefact, no log, no cross-check has been added for nine consecutive rounds, and the newest external check is still R23's. The only round-39/40 product **about** Daytona is `[F11]`'s register, which adds **no measurement** and says so in its own `TIER: EVIDENCE` line (`:3`). §1 L10 carries the four claims I re-verified; the two that matter for a paper are the two that are **wrong in the archive's own prose** — the `(2,−2)` drift label and the `1024×1024` sweep resolution — and neither moves a count.

**One consequence for the release body, written here so it cannot be discovered late:** the Daytona numbers a reader will want to quote (`816,100,200 / 816,100,200`, `T_entry` min `162` / median `9,977` / mean `10,061.9` / max `248,607`) are **the archive's**, not this campaign's re-measurement, and the archive's own defect `D8` (`SUMMARY.md:404`) says the median is non-reproducible. A release body may quote min/mean/max with that caveat and should **not** quote `9,977` as measured.

---

## 6. LEAD-PROSE-CORRECTIONS

Seven corrections, each with the line I opened. They are ordered by cost if a release body inherited the uncorrected version. **Four are new this pass; three are corroborations of round 39's own self-corrections, recorded so the record is not read as having caught everything.**

| # | the record says | what is true | how I verified |
| :-: | :--- | :--- | :--- |
| **PC1** | `:8017`–`:8019`: "`--quiet` returns `PASS_PARTIAL` for **both** accepted round-39 modules, **and the tool prints why**: `PARTIAL UNPRINTED_DEF_PROP=['r149_unicyclic_revisit_le_one_open']` … `['ci105Band0Holds', 'ci105_step_open_obligation', …]`" | **The verdict is `--quiet`'s; the two reason strings are the default batch mode's.** Under `--quiet` the tool prints `flags=0` and **no** `PARTIAL` line; the `UNPRINTED_DEF_PROP` strings appear only in batch mode. Both halves are real, the citation splices two modes, and `flags=0` beside `verdict=PASS_PARTIAL` is the tool's own `soft`-vs-`flags` conflation, not a contradiction in the data | `python3 scripts/gate_round39.py --quiet` (3 lines `DEFROW_SUMMARY … flags=0`; `GATE_VERDICT=PARTIAL_PRESENT`; real exit **1**) vs `python3 scripts/gate_round39.py` (prints `PARTIAL UNPRINTED_DEF_PROP=['r149_…']` at its line 15 and `['ci105Band0Holds', 'ci105_step_open_obligation', …]` at line 29). Source: `gate_round39.py:899` (soft string), `:1790`–`:1794` (`flags=%d` under quiet), `:1825` (verbose gate) |
| **PC2** | `:8010`: "**The new result is the emptiness**, and I checked the mechanism independently" | **The emptiness is `S108`'s (round 31); `S116` adds the explicit `∃`-negation form and the bundle.** `S116:108`–`:123` is `exact S108.s108_no_odd_P_candidateGeom P w (by omega)` — one `omega` step, and `S108`'s docstring already tabulates `(1, impossible)` and `(3, impossible)`. Calling it the round's new *result* understates `[S116]`'s real contribution (the bundle + inhabitation) and overstates its novelty. The record's mechanism paragraph (layer table ⇒ `P + 2c ≡ 0 (mod 4)` ⇒ `P` even) is a valid re-derivation but is **not** the file's proof route | `S116CandidateGeomNecessityBundle.lean:108`, `:116`, `:125`, `:136`; `S108CandidateGeomAllResidues.lean:165`–`:168` (`cases hc : S87.candidateGeom P w`), `:24`–`:29` (the four-row table incl. "impossible") |
| **PC3** | `:8050`: the six uniform closed forms are "`ci106_E_b1_r1_uniform` at `L = 10t − 1` **through** `ci106_S_b1_r8_uniform` at `L = 17t − 2`" | **A range reading is wrong for two of the six.** The witnesses are `10t−1` (`:754`), `17t−1` (`:771`), **`9t`** (`:788`), **`10t−2`** (`:805`), `17t−1` (`:818`), `17t−2` (`:835`). `9t < 10t−1` and `10t−2 < 10t−1` for every `t ≥ 2`, so "from `10t−1` through `17t−2`" excludes two of the six by inequality | the six `theorem` lines above, each opened; the witnesses are in their statements, not in the header's summary (`:30`–`:32`) |
| **PC4** | `:8168`: "**Predictions, and the test I am waiting on** … if it disagrees, **the recurrence is wrong and this acceptance is void**" — against `:8177`: "`L = 13, 14` are the recurrence's **output**, not enumerated censuses" | **They are kernel theorems about the census, and the falsification clause cannot fire.** `a315_census` **is** `(a296_cutFreeList 8 L).length` (`:80`), `a315_rec_eq_census : ∀ L, a315_rec L = a315_census L` (`:314`) is proved unconditionally, so `a315_census_13 : a315_census 13 = 5152` (`:366`) is a theorem about the census, not a prediction. If F9 disagrees, the disagreement is about F9's implementation route or about the **shared** `cutFreeBelowDec` reading — not about the recurrence law, which is proved from `a315_rec_eq_census` + `a315_recurrence_law`. The same block's ceiling sentence is the correct one; the two sentences contradict each other in adjacent paragraphs | `A315CutFreeTransferRecurrence.lean:80`, `:283`, `:314`, `:360`, `:363`, `:366`, `:370`; record `:8168` vs `:8177` |
| **PC5** | `:8195`: "module (snapshot) … 421 lines, 19,571 B, md5 **`444a11db05cf0f80b82a799b68f96714`**" | **That snapshot is not on this disk; the current file is different bytes, and every rejection sentence is attached to a digest nobody can re-read.** `md5sum` = `5012fca9d73d560084bb5d6dad67e642`, **418 lines**, **19,541 B**, mtime `20:51:51.840` — the lane wrote **after** the `20:50:41` gate. The record *says* this in prose (`:8187`, `:8209`) but its table still prints the vanished digest as the row's identity. Grade `[P]`; the fix is one column, "reachable at read time: no" | `stat -c '%s bytes mtime=%y'` and `md5sum` on the path; `grep -rn '444a11db05cf0f80b82a799b68f96714' .` → only `CAMPAIGN_STATE.md:8195`; `gate_A314.log:1` (gate time) vs file mtime |
| **PC6** | `:8005`: "the file uses `S87.candidateGeom`, `S87.maskWord`, `S100.s100_countTrue` **verbatim**" | **True of the imports, false of `maskWord`'s use.** `S87.maskWord` is imported and mentioned in three comments/docstrings (`:55`, `:158`, `:165`) but has **zero term-level occurrences**; the witnesses live in `S103`/`S106` and are pulled in by `exact`. The claim that matters — no local redefinition — is independently true (`grep '^\s*def\s+(candidateGeom\|countTrue\|maskWord)'` empty) | `grep -n maskWord` on `S116…lean` (4 hits, all prose) and `:54`–`:55` (the header's own statement) |
| **PC7** | `:8084`: "the lane's headline '**66/66**' is a **clause** count … the axiom block has **152** rows … Both numbers are right and they are different rulers" | **Correct, and I re-derived both independently** — recorded as a *corroboration* rather than a correction, because the D5 defect class is exactly this and round 39 handled it. `ci108_band0_count_eq = 22`, `ci108_band1_count_eq = 44` and `caseI108_clause_count_eq = 66` are three separate axiom-free `decide`s; `grep -c '^#print axioms'` = **152**; witnesses = **132** = 66 × 2 | `CaseI108…lean:662`, `:663`, `:664`, `:1442`–`:1444`; log rows 152; `grep -c '^theorem ci108_.*_t[45] '` = 132 |

**Two further corroborations, stated so nobody re-opens them.** `:8049`'s "108 witness theorems = 36 × `t ∈ {4,5,6}`" is exact (`grep -c '^theorem ci106_.*_t[456] '` = 108), and `:8076`'s "`r150_corridor_global_open_eq_r137` is `rfl`" is exact (`Round150…:124`–`:126`). `:8043`'s `choice` = 0 for `[CI106]` against `[CI107]`'s 18 is exact (18 measured), and the inference the record draws — "template choice, not necessity" — is the strongest methodological sentence in the round.

**The `t = 3` claim, which is in the *brief* and in the record's prose but in no file, and which I checked arithmetically.** `:8051` says the `L = 17t − 1` form "fails at `t = 1` (`k ≠ 1`) and at `t = 2` (`m = −2` breaks the upper bound) and only holds from `t = 3`". The file states the lemma at `4 ≤ t` (family-canonical) and carries **no** `t = 3` remark, so this is **EVIDENCE**, not a theorem — and it is nonetheless **true**, which I verified from the file's own definitions rather than from the sentence: `clauseE_b1_r8` (`:130`–`:131`) requires `k106 t L = 1 ∧ 8t−1 ≤ L − (9t−1) ≤ m106 t + 1 + 8t ∧ parity`. At `t = 1`, `L = 16`: `k106(1,16) = 2` because `16 > 9·1−2 = 7` and `16 > 18·1−3 = 15` (`:92`–`:96`), so the first conjunct fails. At `t = 2`, `L = 33`: `L − (9t−1) = 16` but `m106 2 + 1 + 8·2 = −2 + 1 + 16 = 15`, so the **upper bound** fails (`m106 t = 2⌊(t−1)/2⌋ − 2 = −2`, `:88`). At `t = 3`, `L = 50`: `k106 = 1` (`25 < 50 ≤ 51`), `26 ≤ 24`? — no: `8t−1 = 23 ≤ 24`, and `24 ≤ 0+1+24 = 25` ✓, parity `(24+24) % 2 = 0` ✓. So the form holds from `t = 3` exactly as the prose says, and the record is right to state the uniform lemmas at `4 ≤ t` rather than at its own guess.

---

## 7. UNVERIFIED — what round 39 did **not** settle, listed rather than omitted

1. **Every wall-clock time.** `1 s`, `2 s`, `3 s`, `4 s`, `6 s`, `11 s`, `12 s` and `1,350 s` come from `gate-logs-2026-12-10-round39/README.md` and `gate_A314.log:2`; **no log carries a timestamp per line**, so a `PASS` duration is a Lead assertion, and `A314`'s `wall=12s` is the only in-log one. `[转述]` for the eight accepted modules.
2. **`|cutFree 10 16| = 39340`.** `a316_cutFree10_L16_first_cell` (`A316…:317`) is a bare `Prop`; the value comes from `/tmp/a316_probe.py`, which I did not read and which is not archived. PREDICTION; enters no total.
3. **`A314`'s gated bytes.** md5 `444a11db…`, 421 lines, 19,571 B: **not on disk**, no copy, no `.olean`. The 25 errors are attributable to that snapshot **on the record's word**. `[P]`.
4. **F9's census.** `research/F9_ROUND39.md` absent; `scripts/fam_census_round39.py` still growing (`101,027 B`, mtime `20:53:32`); no run log, no digest, no `cmp`. The `5152/10304/39340` adjudication is **PENDING** and nothing in this document is inferred from it.
5. **The seven `VERIFIED` SAT rows.** Nothing on this disk certifies them independently of `/root/sat-m1/m1_cert_ledger.md`'s own table: `find /root/sat-m1 -name '*.lrat' -o -name '*.lpr'` = 3 files, all smoke/tool examples. So `P = 14…26` is `VERIFIED` **per ledger**, not per proof object here.
6. **Every round-39 gate-environment claim** — the seven-entry `LEAN_PATH`, the 2-slot `/usr/local/bin/lean` wrapper, `-M1536 -DwarningAsError=true`, "0 warnings" — I verified only the *negative* half (0 `error`, 0 `warning`, 0 `excessive memory`, 0 `ofReduceBool`, 0 `private theorem` lines in all eight logs) plus `A314`'s in-log command header. I ran **no** compile; the positive half is `[L]` on the README's word.
7. **The `S116` probe.** `/tmp/s116_probe.py` and its "0 passing words for every odd `P ≤ 15`" (`S116…:36`) — not read. The *theorem* does not depend on it.
8. **`CaseI105`'/`CaseI107`'s provenance correction** that `CaseI96Family18Assembly.lean` is misnamed (family 19) — `[转述]` from the two headers; I did not open `CaseI95`/`CaseI96`.
9. **Whether `A314`'s 20:51 rewrite would compile.** Ungated, unrun, and its 418 lines are not the 421 the verdict names. If it lands, it is gated on its own bytes.
10. **The `2q + 2 / 4q + 4` law beyond two rungs.** It holds at q = 8 (`[CI105]`: 18/36) and q = 10 (`[CI108]`: 22/44), which is **two points**, i.e. a line through two points. It is not a theorem and no family beyond 18/20 is tested.
11. **Round 37's `choice` ledger (16 rows).** Not re-measurable this pass — round 37's logs are outside my reading, so `Σ(10 of 10)`'s 43 is stated **without** any round-37 contribution and must not be added to the record's cumulative 31.
12. **Anything about the ant.** No trajectory, highway, period, density or asymptotic statement in this document is upgraded by any round-39 artefact; the retraction removed one family of such statements and added none.

---

## 8. Full digests, so every row above can be re-read without this file

```
research/CAMPAIGN_STATE.md                     8230 lines  1317551 B  556d389a3eb77327b057af967a0eff1a   mtime 2026-12-10 20:53:11
  round-39 section                             :7886–:8180      round-40 section   :8181–:8230
  retracted sentence                           :2718 (inline ⚠ RETRACTED marker, same line)

scratch-codex/persist-b/S116CandidateGeomNecessityBundle.lean          194 ls   9640 B  0e726808e2982e529eab7173f38e72b7
scratch-codex/persist-d/CaseI107Family21Prefix.lean                    942 ls  53516 B  c4a8f79226a23e2221afa26a00bd6b17
scratch-codex/persist-d/CaseI106Family18BandOneInhabitation.lean      1136 ls  44449 B  96bb3516a4aabf5f94f1671bf17a55d7
scratch-codex/persist-c/Round150CorridorSymbolicReduction.lean         430 ls  19779 B  c017d646c1b26e4d7fa24fde910041b2
scratch-codex/persist-d/CaseI108Family20BandOneTable.lean             1585 ls  60753 B  faca83d1a576062bb28e6a5440e98fa5
scratch-codex/persist-bprime/BP153VoltageWalkBallot.lean               342 ls  16033 B  3f6eb82163c2daa078e4f88ede8ff585
scratch-codex/persist-a-width/A316CutFreeTenFirstCell.lean             366 ls  16841 B  28cf49d098cd25c646dc0d57f7924c60
scratch-codex/persist-a-width/A315CutFreeTransferRecurrence.lean       465 ls  21785 B  00f32294cac023cae8b52eecbb086290
scratch-codex/persist-a-width/A314CutFreeEightThirteen.lean            418 ls  19541 B  5012fca9d73d560084bb5d6dad67e642   (gated snapshot 444a11db… : [P])

scripts/gate_round39.py                                               1995 ls  90426 B  6bd9458866e93e47168cbdd1991c5e68
research/GATE_TOOL_ROUND39.md                                          423 ls  26889 B  1f47d70219a8c7ac84df7e869b27ef8b
research/DAYTONA_RT5090_SYNTHESIS.md                                   349 ls  37670 B  544914f3941b15b09481e7077c49b4ab
scripts/fam_census_round39.py                                           —     101027 B  fc2593d1f68f9802a49940b8f19e946c   (report ABSENT)
research/PREPRINT_V11_DELTA_V11.md                                     727 ls  93845 B  10559d6d0b96127f9b99680ccc78de5e   footer 306c9a377e5fa6eeea07b2f7def6eeed  VERIFIED

research/gate-logs-2026-12-10-round39/  (11 logs + README.md, 7081 B)
  gate_S116.log    8 rows   err 0  warn 0  mem 0  ofReduceBool 0  private 0
  gate_CaseI107.log 39 rows  err 0  warn 0  mem 0  ofReduceBool 0  private 0
  gate_CaseI106.log 125 rows err 0  warn 0  mem 0  ofReduceBool 0  private 0
  gate_Round150.log 19 rows  err 0  warn 0  mem 0  ofReduceBool 0  private 0
  gate_CaseI108.log 152 rows err 0  warn 0  mem 0  ofReduceBool 0  private 0
  gate_BP153.log   14 rows   err 0  warn 0  mem 0  ofReduceBool 0  private 0
  gate_A316.log    21 rows   err 0  warn 0  mem 0  ofReduceBool 0  private 0
  gate_A315.log    42 rows   err 0  warn 0  mem 0  ofReduceBool 0  private 0
  gate_A314.log    26 rows   err 25 warn 0  mem 22 ofReduceBool 0  private 0  EXIT=1 wall=12s
  gate_Round149.log / gate_CaseI105.log — carried rows, 158 / 120

daytona: research/daytona-2026-12-08/ newest = SUMMARY.md  2026-12-09 23:01:51.396 +0800  35440 B
         find -newermt '2026-12-09 23:01:52'  →  empty

retraction primaries (outside this repo):
  /root/sat-m1/m1_cert_ledger.md     VERIFIED :43–:49 (P=14,16,18,20,22,24,26)   FAILED :50–:55 (P=28,30,32,34,36,38)
  /root/sat-m1/m1_14_38.log          "VERIFIED : 14 16 18 20 22 24 26" / "NOT VERIFIED: 28 30 32 34 36 38" (12:29:37)
  /root/sat-m1  *.lrat/*.lpr          3 files, all smoke/tool (none for P=14..38)
  PeriodicNative/                     5512 entries · 5484 with native_decide · no All38.lean · 0 hits for sat-m1|cake|lrat
```

---

## 9. One licensed sentence

> **In round 39 the campaign retracted its own claim that all thirteen box-relative diagonal-drift periods `P = 14…38` were certified UNSAT — seven were, six were not, and no row licensed a period exclusion — while narrowing Front C's four separately-named residual obligations to a single `def : Prop` proved identical by `rfl`, proving that the `n = 8` cut-free census obeys one first-order recurrence with exactly three boundary corrections, and proving that width 10's first cell is symbolically the width-5 cell — and it admitted no theorem about the ant's trajectory, no family to the ladder, and no new Daytona measurement.**

<!-- footer. This file cannot contain its own digest. `wc -l` and `wc -c` cover the WHOLE file; the md5 covers it MINUS
     these three comment lines (`head -n -3`), and every field below is fixed-width so filling it changes no byte of the body:
     wc -l = 0482   wc -c = 0080814   md5sum(head -n -3) = 388c92d5434c51e0ed7817a5879e9ed6 -->
