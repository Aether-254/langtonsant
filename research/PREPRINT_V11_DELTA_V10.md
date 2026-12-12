# Preprint v11 — Appendix R, delta 10: round 37's settlement, and a `v0.3.1` body that refuses its own Σ

**Lane:** F10, round 38 (paper / release draft). **Owned file:** this one, created. **No other file touched, renamed, edited, compiled or run** — no `.lean` written, no `.olean` read, no `lake build`, no gate tool executed, no census script executed, no `git` write, no tag, no `gh release`, no Zenodo call, and `SingleBlackEarly` / `SingleBlackFull` neither opened nor mentioned except in this sentence. **Snapshot:** `2026-12-10 19:02 +08:00`.

**The disk moved while this was written, twice, and both moves are part of the evidence.**

1. `research/CAMPAIGN_STATE.md` was first read at **7,727 lines** (md5 `8311bcce830d735208a2e79247539601`, end-of-file `:7727` = "Only P2 (`Round147`) still running") and at the snapshot is **7,805 lines / md5 `74be4c36d6f9de6d641e2fb5aca5fd1b`** (mtime `19:00:08`). The +78 lines are round 38's heartbeat appended at `:7728`–`:7805`, an **append**, so every citation above `:7727` was taken from bytes that did not change, and every citation in `:7728`–`:7805` did not exist when I started.
2. `research/gate-logs-2026-12-10-round37/` **did not exist when the round-37 record was written, and held 5 files when I first listed it at 18:59; it held 8 entries at 19:00**, the three new ones being `gate_CaseI103…log`, `README.md`, and the two `REJECTED_Round147…` logs. I therefore measure the archive as it stands at the snapshot and say so per row, rather than pretending I saw a stable directory.

**Predecessor:** `research/PREPRINT_V11_DELTA_V9.md` — **403 ls, 50,887 B, md5 `7f00fd30c9954187916b8bc555e46b7a`**, re-measured this wake. Its own footer claims `md5sum(head -n -3) = 803fed996063cfcb124c734cf65fc79e`; I recomputed that exact command and got **`803fed996063cfcb124c734cf65fc79e`** — the predecessor's self-measure is **verified**, which is the first time in ten deltas that a footer field could be checked instead of trusted. Its skeleton, scope tags, `LICENSES`/`DOES-NOT-LICENSE` pairing, `—` rule and Σ refusal are carried forward **in shape**; its §2 (round 36) is settled and is not restated here, and its §7 UNVERIFIED list is closed or explicitly re-opened item by item in §7 below.

**Verbs used:** `wc`, `stat`, `md5sum`, `grep`, `ls`, `find`, `sed`, `head`, `tail`, `awk`, `sort`, `uniq`, `cmp`, `date`, and **two** `python3` heredocs, both disclosed: one counted the element lists of `Round147`'s `ch10_*` chunk definitions (read one file, printed seven integers), one summed the Σ columns of §4 from integers printed earlier in this same document (read no file at all). Neither imported a project module, neither wrote a byte, and neither is a measurement I could not have done by hand.

---

## 0. Reading guide

### 0.1 Scope tags

Unchanged from delta 1 §0.1: `[K]` kernel theorem · `[K0]` kernel, axiom-free · `[KD]` kernel whose content is a finite `decide` · `[O]` open `def … : Prop` · `[E]` external computation, outside the kernel · `[?]` self-reported with no archived log · `[N]` no artifact · **`[R]` rejected** (a file that exists and did not pass the gate) · **`[M]` missing** (no file). `def : Prop` is never a theorem.

**Two tags are new this round, and they are round 38's only contribution to the apparatus** (`research/CAMPAIGN_STATE.md:7801`, rule 3, "archive provenance is part of the verdict"):

`[L]` the log is a **Lead** compile of the accepted bytes · `[LN]` the log is the **lane's own** compile, archived after the fact. A Σ may sum `[L]` rows only. Every log cited below carries one of the two, taken from `research/gate-logs-2026-12-10-round37/README.md` and `research/gate-logs-2026-12-10-lead-recheck36/README.md`, and where the label and round 37's prose disagree I print both (§3.4 D1).

### 0.2 Citation key — the six accepted `.lean` modules, and the one that is not

Every cell 实测 this wake from the module bytes unless marked `[转述]`. `log` = the archive log whose 134/29/23/56/15/26 rows are the basis of the axiom column, with provenance.

| key | module (`scratch-codex/…`) | md5 | lines | bytes | thm | prints | zero-ax | `choice` | log | prov | status |
| :--- | :--- | :--- | ---: | ---: | ---: | :-: | -: | -: | :--- | :-: | :--- |
| `[A310]` | `persist-a-width/A310CutFreeEightTwelveRepair` | `75b2d32d5ce5` | 964 | 59,188 | **134** | **134** | **0** | 0 | `gate_A310…log` | `[L]` | **PASS** |
| `[A311]` | `persist-a-width/A311CutFreeEightDeficitStructure` | `a7b630f32e47` | 426 | 18,963 | 29 | 29 | **12** | 0 | `gate_A311…log` | `[LN]` | **PASS** |
| `[BP151]` | `persist-bprime/BP151VoltageSignCountExact` | `20068809a43d` | 448 | 22,162 | 23 | 23 | 2 | **12** | `gate_BP151…log` | `[LN]` | **PASS** |
| `[CI103]` | `persist-d/CaseI103Family19Band0PerClause` | `087d2c1e3890` | 646 | 34,444 | 56 | 56 | **52** | 0 | `gate_CaseI103…log` | `[LN]` | **PASS** |
| `[CI104]` | `persist-d/CaseI104Family17AssemblyObligation` | `6ae247528f69` | 456 | 23,216 | 15 | 15 | 8 | **4** | `gate_CaseI104…log` | `[LN]` | **PASS** |
| `[R148]` | `persist-c/Round148RankUsedCrossWordThresholds` | `f8ba8350e702` | 405 | 18,002 | **24** | **26** | 18 | 0 | `gate_Round148…log` | `[L]` | **PASS** |
| `[R147]` | `persist-c/Round147UnicyclicRankOneWindow` | `ca74da31ce4c` | 2,609 | 636,455 | 268 | 268† | **—** | **—** | 2 REJECTED logs | — | **REJECTED `[R]`** |
| **Σ(6 accepted)** | — | — | **3,345** | **175,975** | **281** | **283** | **92** | **16** | 6 of 6 | mixed | §4.2 |

**† `[R147]`'s 268 prints are in the source and zero were measured.** The file declares 268 `theorem`s and 268 `#print axioms` lines (`:2342` onward); the audit block **never executed**, so its printed-row count is `268 declared / 0 measured`. That is not a `—` in the "unmeasured" sense (§4.6) — it is the count of an artifact that does not exist — and it is why no numeral from `[R147]` is in this document. `thm ≠ prints` in two rows here, for opposite reasons: `[R148]` prints **26** rows for **24** theorems (its two `def : Prop`, `:273` and `:373`, are printed and are honestly axiom-free), while `[A310]` prints 134 for 134 theorems and does **not** print its own `def : Prop` at `:785`. Both are correct; `thm = prints` is a heuristic, and round 36's `Σ 117` is the number it produced (§3.2 C2).

### 0.3 The two tools, the census, and the paper artifact

| key | path | md5 | lines | bytes | tier |
| :--- | :--- | :--- | ---: | ---: | :--- |
| `[GATE37]` | `scripts/gate_round37.py` | `9efeb330701d` | 5,102 | 242,663 | tool |
| `[GATE37DOC]` | `research/GATE_TOOL_ROUND37.md` | `39f32e4b3f3b` | 562 | 33,837 | tool report |
| `[F9C37]` | `scripts/fam_census_round37.py` | `fec90a4129e6` | 1,796 | 74,318 | `[E]` |
| `[F9-37]` | `research/F9_ROUND37.md` | `19160185e80d` | 574 | 30,531 | `[E]` |
| `[F9C37LOG]` | `fam_census_round37.all.log` | **—** | **—** | **—** | **ABSENT** |
| `[D9]` | `research/PREPRINT_V11_DELTA_V9.md` | `7f00fd30c995` | 403 | 50,887 | paper |

**`[F9C37LOG]` is the round's single `—`, and it is the reason the ten-lane Σ refuses.** Both `research/F9_ROUND37.md:459` and `research/CAMPAIGN_STATE.md:7504` record the census output as **150 lines, md5 `714c7f60f78f5968d3451cdfac2eb6a5`, "both runs"**. A digest search over every `*.log` in the repository and in `/tmp` modified after 17:30 finds **no file with that digest** (§SELF-MEASURE, command 9). The round-36 census logs, by contrast, are on disk and byte-identical to each other (`80223cc3eaea0e5191a0d00cd2a82a5a`, `cmp` clean) — so this is a **regression inside the same campaign**, not a standing convention. I cannot read bytes that are not there, so the `[E]` column of the `[F9C37]` row prints `—`, and every Σ containing that row is refused by the stated rule.

---

## 1. What round 37 is

### 1.1 The shape, in one paragraph

Round 37 was dispatched to **repair** round 36's rejection and to **close four release-gate items**. It did both, and it also produced the campaign's sharpest negative result of the last five rounds. The repair succeeded: `A309`'s `n = 8` story became `[A310]`'s **134 kernel theorems**, including `|cutFree 8 12| = 2576` (`:724`) and the doubling break at `11 → 12` (`:756`), and the failure mode was diagnosed as a **memory product**, not mathematics (§3.1, §3.4 D5). Around it: `[A311]` turned "odd widths are dead" from a round-30 prose remark into a **universal parity theorem** (`:178`) while deliberately *not* claiming the `176`; `[R148]` **refuted** the campaign's most natural Front-C shortcut by kernel witness, `¬ r148_blank_dominates` (`:301`), at `(twoBlack, 56)`; `[CI103]` closed band 0 **per clause** (20 `_t4` + 20 `_t5` theorems); `[CI104]` assembled family 17's band-1 recurrence and then proved its own slice **fails** to close; `[BP151]` booked B′'s sign fibers exactly with **no horizon hypothesis**; and `F8`/`F9` split the witness axis and re-counted the family-19 partition a third and fourth way. Against that: **`Round147` is `REJECTED`** — 2,609 lines, 0 measurable rows, the campaign's **second** memory-cap death (§1.3).

### 1.2 The tally, and one Lead sentence that is one row too wide

`research/CAMPAIGN_STATE.md:7767` reads: "**Round-37 final ledger: 10 dispatched, 10 settled = 9 `PASS` + 1 `REJECTED`.** Across **the eight Lean lanes accepted**: … **16 `Classical.choice` rows** (BP151 12, CaseI104 4)".

The `9 + 1 = 10` is right. The `16` is right and I measured it (`12 + 4`, §4.2). But **"the eight Lean lanes accepted" is six**:

| outcome | lanes | count |
| :--- | :--- | -: |
| `PASS`, `.lean` module | P1 `A310`, P3 `A311`, P4 `BP151`, P5 `CI103`, P6 `R148`, P7 `CI104` | **6** |
| `PASS`, tool / census / paper | F8 `GATE37`, F9 `F9C37`, F10 `D9` | **3** |
| `REJECTED` | P2 `Round147` | **1** |
| **total** | — | **10** |

**6 + 3 + 1 = 10**, and the Lean lanes **dispatched** were 7, of which 6 were accepted. `8` is not any count in this table. This is the same genus as round 36's `9 gated = 8 PASS + 1 PASS_PARTIAL` (which summed to 11): **a total whose label covers more rows than the rows it counts** — the exact error V9 §5.3 adopted a forward rule against. Recorded, not edited (`:7801` rule 3 is the Lead's, `:7767` is the sentence; §3.3 E4).

### 1.3 The two `REJECTED` files, stated once and applied everywhere below

> **`A309` is UNVERIFIED / REJECTED** (round 36, 256-word chunks, 100-row audit with 8 literal `sorryAx`). It is not a theorem source, not an axiom profile, not a line in any Σ, and no numeral of it is quotable.
> **`Round147` is UNVERIFIED / REJECTED** (round 37, 32-word chunks × 10-step trajectories, 100 memory-cap errors, 0 audit rows). **Nothing in its 2,609 lines is quotable** — no numeral, no `#print axioms` row, no witness — and the corridor cell it was dispatched to fill (`Round139`'s rank-1 window at `N = 10/11/12`) is **still empty**.

Both are excluded from **every** Σ in §4, not as rows with `—` cells but as **non-rows**: their axiom columns are not "unmeasured", they are **invalid** (§4.6).

---

## 2. The round-37 delta: ten rows, each with its quartet

### L1 `[A310]` — the repair, and `2576` becomes kernel (964 ls · `75b2d32d5ce5` · `[L]` 190 s `[转述]`)

**PROVED (kernel).** Five closed censuses over `a296_cutFreeList 8 ·` at `L = 8,9,10,11,12` — `172` (`:676`), `344` (`:685`), `688` (`:696`), `1376` (`:709`), **`2576`** (`:724`); the doubling law through `L = 11` (`:745`); its **failure** at the step `11 → 12`, `¬ (|cutFree 8 12| = 2·|cutFree 8 11|)` (`:756`); both `L = 12` witnesses — the all-`false` word is cut-free (`:764`), `110000000000` is not (`:771`); and an 11-conjunct `def a310_honesty_boundary` (`:785`) that is **proved** by `a310_honesty_boundary_holds` (`:799`), never asserted bare. The assembly mechanism is stated in the header and is the whole reason the module exists: **124 chunk lemmas**, each a `decide` over `(a296_allWords 6)` — **64 words** — summed by `List.countP_append` / `countP_map` (`:8`–`:10`). 4 + 8 + 16 + 32 + 64 = 124 chunks, plus 10 non-chunk theorems = **134**.

**LICENSES** — the `n = 8` census is now **kernel, finitely, at five widths**, and the conflict protocol of round 37 resolves **in the kernel's favour**: three independent computations (F9 route A, F9 route B, the Lead's own twenty-line enumerator) said `2576`; `[A310]` says `2576`; the agreement is total, not just on the deficit. Second, it licenses a *method*: a `decide` over a 64-word base list plus `countP_append` is a census a reader can re-run in 190 s on the campaign's own cap, and it is the first accepted module in this campaign with **zero** axiom-free rows — every number is `decide` over `[propext]`/`[propext, Quot.sound]`, which is what a module made entirely of numerals *should* look like.

**DOES NOT LICENSE** — **nothing about `n ≠ 8`**, nothing at `L > 12`, no asymptotic rate, no statement about the transport map. And its docstring at `:752` says the doubling law "BREAKS at `L = 11`" while its own name (`:756`) and round 37's record both say `L12`; the parenthetical "(the step `11 → 12`)" is correct, so this is a one-word prose slip inside an accepted module, the same genus as `[CI101]`'s `_open`-on-a-proved-fact. It is recorded (§3.4 D5) and **not** fixed: fixing it would change an accepted md5 for a word.

**AXIOM PROFILE** — `[]` **0** · `[propext]` **131** · `[propext, Quot.sound]` **3** · `choice` **0** · `sorryAx` **0** · 134 rows. 实测 from `gate_A310CutFreeEightTwelveRepair.log` (134 lines, 134 audit rows, `131 + 3 = 134`).

### L2 `[A311]` — the `k = 6` mechanism as a theorem, and the `176` left unasserted (426 ls · `a7b630f32e47` · `[LN]` 2 s `[转述]`)

**PROVED (kernel).** The row-level collapse `a311_matchAt_uniform_iff` (`:118`): for any `p : Row` and any `k`, `MatchAt k p p p p ↔ p.ev.length = k ∧ p.od.length = k ∧ cnt ev = cnt od ∧ cnt ev + cnt od = k` — i.e. under the uniform transport the predicate is `2·cnt(ev) = k`. Its universal consequence `a311_odd_widths_dead_every_word` (`:178`): **for every `m`, every length `L`, every word `w`, `¬ matchAt (2m+1) w`** — by parity, with no enumeration. The read-off `a311_live_widths_eight` (`:255`): `∀ k < 8`, a **length-12** word matches at `k` iff `k ∈ {2,4,6}`; the sharpness pair `a311_width_six_first_live_at_twelve` (`:285`): `matchAt 6 w → 12 ≤ L`, plus a match at `L = 12` and a non-match on its length-11 prefix. The arithmetic `a311_deficit_arithmetic : 2752 - 2576 = 176` (`:304`), and `a311_count_5_12 : (a296_cutFreeList 5 12).length = 2752` (`:300`) from `A304`.

**LICENSES** — the mechanism underneath `2576` is now a **universal**, not a table: odd widths die structurally, the live set at `L = 12` is exactly `{2,4,6}`, width 6 cannot bite below `L = 12`, and `2752 − 2576 = 176` is `Nat` arithmetic. A future width argument can **cite** `:178` instead of re-deriving parity per family.

**DOES NOT LICENSE** — **`176` is not claimed.** `a311_deficit_count_identity` (`:310`) and `a311_deficit_mechanism_open` (`:348`) are bare `def : Prop`, never asserted (§SELF-MEASURE grep, 4 `def : Prop` in the file, 0 `:= True`). Its own rationale for that is honest and now **stale in a way worth recording**: the docstring says "`A310` has NO `.olean` in this checkout", and at the snapshot `A310CutFreeEightTwelveRepair.olean` **exists** (471,344 B, mtime 18:19) — so a round-38 lane may now close the Prop *by instantiation* rather than by census, which is exactly what round 38's P2 was dispatched to do. Also not licensed: any per-`k` exclusion count, any `n ≠ 8`, any asymptotic law.

**AXIOM PROFILE** — `[]` **12** · `[propext]` **1** · `[propext, Quot.sound]` **16** · `choice` **0** · `sorryAx` **0** · 29 rows (`12 + 17 = 29`). 实测 from `gate_A311…log` (29 lines). The source has **30** `#print axioms` occurrences and **29** audit lines: the thirtieth is the phrase inside the doc header (`:22`), which is the counting trap this campaign has now paid for in four consecutive rounds.

### L3 `[BP151]` — B′ fully booked, with no horizon cap (448 ls · `20068809a43d` · `[LN]` 1 s `[转述]`)

**PROVED (kernel).** `bp151_nonnegCount` (`:85`) and `bp151_posCount` (`:89`) are `countP` over **BP148's canonical word list** with **BP143's canonical `Q`** — no local redefinition of `bp143_`/`bp148_`/`bp150_` anywhere in the file (grep: zero), which is the cheapest way this lane could have been faked and was not. Then, with **no horizon hypothesis**: `bp151_nonneg_count_even (m)` (`:335`), `2·nonnegCount(2m) = 2^(2m) + C(2m,m)`; `bp151_nonneg_count_odd (m)` (`:344`), `nonnegCount(2m+1) = 2^(2m)`; and the three-conjunct `bp151_strict_positive_count` (`:373`). Two closed-numeral witnesses at 0 axioms (`:398`, `:404`), plus `:410` (`N = 4`) and `:416` (`N = 3`).

**LICENSES** — the exact **cardinality of every sign fiber** of the retired linear re-encoding `Q = N − 2·popcount` is a theorem, for all `m`. Consequence a reader may rely on: **nothing about this object can be "discovered" later by counting** — B′ is not merely retired, it is enumerated. And the odd-`N` case is genuinely *not* smaller than the even one (`Q > 0 ⟺ 2p < 2m+1 ⟺ p ≤ m`, the same condition), which a reader who expects strictness will read as a bug until they check the parity.

**DOES NOT LICENSE** — no `o(N)`, no sublinear bound, no midpoint-word, no highway, and **no revival of Front B′**: `bp151_front_bprime_still_retired` (`:390`) is a proved **conjunction of the two identities** — its name asserts a retirement its statement does not contain, the same identifier-overstates-statement class as `[BP150]`'s `:364` and `[CI100]`'s clause count. It must not be quoted as "retirement is proved".

**AXIOM PROFILE** — `[]` **2** · `[propext]` **3** · `[propext, Quot.sound]` **6** · `[propext, Classical.choice, Quot.sound]` **12** · `choice` **12** · `sorryAx` **0** · 23 rows (`2+3+6+12 = 23`). 实测 from `gate_BP151…log`. **The 12 is the campaign's highest**, all twelve tracing to the `Int`-`omega` iff lemmas (`:235`, `:241`, then the fiber-sum rewrites).

### L4 `[CI103]` — band 0 per clause, and the mirror is faithful (646 ls · `087d2c1e3890` · `[LN]` 5 s `[转述]`)

**PROVED (kernel).** The partition measured **as four list lengths**, not by subtraction: `ci103_band0W_count = 10` (`:204`), `ci103_band0S_count = 10` (`:205`), `ci103_band0_count_measured = 20` (`:206`), `ci103_band1_count = 40` (`:459`), `ci103_band2_count = 24` (`:460`), `ci103_band3_count = 4` (`:461`), and the total `ci103_partition_total_measured` (`:466`). Then **20 `_t4` and 20 `_t5` per-clause theorems**, each a closed-numeral witness `⟨L, by decide⟩` on an `Int` index (`:472` ff.), the bulk conjunction `ci103_band0_all_hold_5 : ci103Band0Holds 5` (`:524`), the family identity read **from source** (`:556`, `:567`), and `ci103_enters_no_ledger` (`:578`).

**LICENSES** — the 20 band-0 clauses are **no longer covered only by `[CI99]`'s bulk theorem**: every one of them is non-empty at `t = 4` *and* at `t = 5`, individually. That closes the cosmetic gap that let round 36's mislabelled complement (`band23 = 48`) hide for a whole round, and it does so **per clause**. Second, the mirrored clause bodies were diffed against `CaseI99` mechanically by the Lead (88 compared, 0 mismatches `[转述]`), so the "measured count over a local copy" hazard is named and checked rather than assumed.

**DOES NOT LICENSE** — non-emptiness at `t ∈ {4,5}` of an **extrapolated, non-BFS-cross-checked** clause table. No completeness of the table, no global `min_t = 5`, no BFS truth, family 19 unproved. `ci103_enters_no_ledger` is a **proved conjunction stating exactly that**, which is the disclaimer `[CI101]` needed and `[CI103]` supplied.

**AXIOM PROFILE** — `[]` **52** · `[propext]` **2** · `[propext, Quot.sound]` **2** · `choice` **0** · `sorryAx` **0** · **56** audit rows in a **59-line log** (`52+4 = 56`). 实测; the three extra lines are the log's first three, `10 / 10 / 20` (§3.4 D4), and they are the only place in this document where a number in a gate log is **not** an audit row.

### L5 `[CI104]` — family 17's recurrence composes, and the slice proves its own failure (456 ls · `6ae247528f69` · `[LN]` 1 s `[转述]`)

**PROVED (kernel).** The parameters read from source, `ci104_params_from_source` (`:122`) and `ci104_b_qr_decomp : b86 t = 7*t + (t-1)` (`:142`); the recurrence over the **whole `pred86` domain**, `ci104_band1_recurrence` (`:220`); the exact displacement `ci104_band1_drift_exact` (`:300`) and the level neutrality `ci104_drift_level_neutral` (`:313`); the east-band-1 slice with **both** halves, `ci104_east_b1_step_open` (`:343`), from 7 fine lemmas with the parity hypothesis `h3` threaded verbatim; and six closed-numeral witnesses (`:369`–`:393`) including `a86 4 = 35`, `b86 4 = 31`, `cap86 4 = 97`, `pred86 4 35 east`.

**LICENSES** — the campaign's **second real assembly**: a band-1 recurrence composed from twelve existing lemmas, plus one slice where the **closure** half is proved as well. And it licenses a *negative* with a witness: `ci104_enters_no_ledger` (`:424`) is a real theorem about a concrete state — the east step from `(t, L, d) = (4, 35, east)` lands at `L = 4` heading `south`, where `pred86 4 4 south` is **false** because all three of its clauses are false (`[转述]`, Lead's `/tmp` probe). So the file does not merely disclaim, it **exhibits** what is missing.

**DOES NOT LICENSE** — family 17 is not proved; the three obligations (`ci104_step_open_obligation` `:163`, `ci104_no_drift_obligation` `:182`, `ci104_excess_obligation` `:199`) are bare `def : Prop` with real quantifiers and are **never asserted**; and one slice's recurrence is not the assembly. The missing object is the wider multi-band table, now named by a **state** rather than by a paragraph.

**AXIOM PROFILE** — `[]` **8** · `[propext]` **1** · `[propext, Quot.sound]` **2** · `[propext, Classical.choice, Quot.sound]` **4** · `choice` **4** · `sorryAx` **0** · 15 rows (`8+1+2+4 = 15`). 实测 from `gate_CaseI104…log`.

### L6 `[R148]` — `blank` is not extremal: the natural conjecture is refuted by the kernel at `N = 56` (405 ls · `f8ba8350e702` · `[L]` 5 s `[转述]`)

**PROVED (kernel).** The step law `r148_step_by_one` (`:116`) and monotonicity (`:130`, `:137`) for **every** state; four thresholds as `decide` leaves, `r148_T_blank = 15` (`:158`), `r148_T_single = 16` (`:164`), `r148_T_twoBlack = 23` (`:170`), `r148_T_twoBlackDiag = 16` (`:176`), plus their totality (`:188`) and closed certificates (`:200`–`:218`); the ordering (`:327`) and the **one** coincident pair proved rather than observed (`:339`). And the round's headline: `r148_blank_dominates` (`:273`) is a real `def : Prop` —

```
∀ (w : State), w ∈ r148_words_others → ∀ N, N ≤ r148_H → rUsedUpTo w N ≤ rUsedUpTo blank N
```

with `r148_words_others := [sb, tb, tbd]` (`:106`) and `r148_H := 120` (`:78`) — and `r148_blank_dominates_refuted : ¬ r148_blank_dominates` (`:301`) is **proved**, on `rUsedUpTo blank 56 = 11` (`:279`) and `rUsedUpTo tb 56 = 12` (`:284`).

**LICENSES** — **the shortcut "analyse `blank` and you have bounded everything" is dead**, by kernel witness, at a named horizon and a named word. That matters because `Round142`/`Round143`/`Round146` built the campaign's rank ladder on `blank`, and `blank` is the only word with a per-word ladder. Any future claim of the form "suffices to analyse `blank`" now has to pass through `:301` and fails for `N ≥ 56`. Second, the naming polarity is **correct** and checked: the name that says "dominates" belongs to the **unproved-and-false** `def`, the name that says "refuted" belongs to the theorem — the opposite of `[CI101]`'s `_open`-on-a-proved-fact, and the shape every future negative should copy.

**DOES NOT LICENSE** — `r148_cross_word_global_open` (`:373`, the `∀ N` version) is a bare `Prop`, never asserted; a finite check cannot prove it, and since its bounded instance is **false** the global one is **false too** — the file does not bother to say so and this document does. Every threshold and every dominance fact is confined to **four reference words**, never `∀ s : State`; `r148_words_others` is three words, not the state space.

**AXIOM PROFILE** — `[]` **18** · `[propext, Quot.sound]` **8** · `choice` **0** · `sorryAx` **0** · **26** rows for **24** theorems (`18+8 = 26`): the two extra prints are `r148_blank_dominates` (`:273`) and `r148_cross_word_global_open` (`:373`), both axiom-free, both honestly printed. 实测 from `gate_Round148…log`.

### L7 `[GATE37]` — `PASS`, and its `REJECTED` is a record verdict wearing a module verdict's name (`9efeb330701d`)

**PROVED (tool, by execution — `[转述]`; this lane runs no tool).** `--selftest` → `SELFTEST_PASS=152/152` (POS 83/83, NEG 69/69), `SELFTEST_FORMAT_CHECK … numerator_is_not_denominator=True`, seven artifact flip controls each moving **the counted object**, and `SUBPROCESS_IMPORTED=False` / `AST_SUBPROCESS_CALLS=0` so the tool **cannot start a compiler**. On the real module `A304` the three axes behave: `WITNESS_ZERO_AXIOM 0 → 1` (informational), `WITNESS_PRESENT 1 → 1` (**no movement**, verdict axis), `verdict PASS → PASS` (**no movement**), while the same single-row flip replayed through the unmodified round-36 tool moves `PASS_PARTIAL ↔ PASS` — the exact axis round 36 was told to fix, now pinned by a control that renaming cannot satisfy.

**LICENSES** — the witness split exists and holds; round 34 re-measures **7/7 `PASS`** (the round-36 tool's demotions were axis artefacts, not bytes); round 35 gives `WITNESS_PRESENT_TOTAL=133` vs `WITNESS_ZERO_AXIOM_TOTAL=128`. And the tool **agrees with V9's refusals**: pointed at the round-36 archive it prints `FAIL` for `Round146` (0-byte log) and `A308` (compile-error log), and `MISSING_LOG` for `Round139` — three record defects, correctly labelled `UNMEASURED`.

**DOES NOT LICENSE** — **any mathematical claim**, and **not the word `REJECTED`**. Re-run against the Lead's own re-check logs, the tool still returns `REJECTED` for a module whose bytes pass compile, axioms and witness, driven by one line: `! NO_DECLARATION … no <M>.summary and no <M>.lean.summary`. The campaign's gate never required a `.summary`; this tool does. Both are legitimate; they must not share a word. **Round-38 F8 item:** split `RECORD_VERDICT` (`COMPLETE`/`LOG_MISSING`/`LOG_EMPTY`/`LOG_ERROR`/`NO_DECLARATION`) from `MODULE_VERDICT`. And the lane's own disclosed hole stands: `WITNESS_PRESENT` is **sound but not complete** — the closed-numeral/`∃` whitelist does not see bare-application statements (7 across these six modules, 5 of them in `[CI102]`), which it prints as `WITNESS_NOT_COVERED` rather than widening the axis by redefinition.

### L8 `[F9C37]` — `PASS` on two byte-identical runs, and **its bytes are gone** (`fec90a4129e6` · `[E]`)

**PROVED (external computation — `[转述]`; and see the `—`).** The `n = 8` table `1,2,4,8,12,24,48,96,172,344,688,1376,2576` against `n = 5`'s `…2752`; per-word agreement of two routes `8191/8191` at both `n`; the `L = 12` exclusive widths `k=2 : 1024`, `k=4 : 320`, `k=6 : 176`, `union{2,4} = 1344`, `union{2,4,6} = 1520`; the decomposition `2752 − 2576 = 176` vs `exclusive(6) = 176 → MATCH`; `FAM19_PARTITION=88=20+40+24+4`, `EMPTY_AT_T4=2 ['clauseN_b3_B','clauseW_b2']`, `EMPTY_AT_T5=0`; `TIER: EVIDENCE. Nothing here enters the Lean trust base.`

**LICENSES** — `2576` and `176` are reproduced by a **code-disjoint** path, and the deficit is a **single-width effect with no interaction term**: `exclusive(6) = 176` exactly, so no word at `L = 12` is cut by `k = 6` **and** already cut by `k ≤ 4` in a way that would make the union smaller. That is sharper than "doubling breaks": the `k = 6` check **adds 176 exclusions and removes none**. And deliverable 5 separates two mechanisms the campaign had been treating as one: `W_b2` is empty at `t = 4` because the **interval is empty** (`m86 4 − 1 = −1`), `N_b3_B` because the **singleton parity fails**.

**DOES NOT LICENSE** — theorem status for anything; and, since `[F9C37LOG]` is **absent from disk**, not even its own bytes. `2576` is exact **given** `a296_toBlock = (r,r,r,r)` — four identical rows — and **nothing in this campaign derives that transport from an ant trajectory**; if realisable blocks are not uniform, the `176` moves with the transport and the whole `43/64` line inherits the assumption. Also not licensed: nothing above `t = 200`, `L = 20`, `n ∉ {5,8}`.

**EVIDENCE PROFILE** — `—` **(log absent)**. The digest `714c7f60f78f5968d3451cdfac2eb6a5` / 150 lines is `[转述]` at `research/F9_ROUND37.md:459` and `research/CAMPAIGN_STATE.md:7504`; no file on disk matches (§SELF-MEASURE command 9). This is V9's D5 genus — *an archive that does not contain the artifact it indexes* — recurring two rounds after being named.

### L9 `[D9]` — the predecessor, and its footer survives re-measurement (403 ls · `7f00fd30c995`)

**PROVED (paper, self-consistency only).** Round 36's ten rows with pairs, both `LEAD_MICROFIX`es with old and new md5, three `ERRATA`, the `Σ` **refusal**, and four `RECORD DEFECTS` (D1–D5).

**LICENSES** — round-36 facts only, and one thing more, which is new: **its own footer field is verifiable**. `md5sum(head -n -3)` reproduces `803fed996063cfcb124c734cf65fc79e` exactly as claimed, and its `wc -l = 403` / `wc -c = 050887` both hold at the snapshot. A delta that can be checked from the outside is the only kind worth writing.

**DOES NOT LICENSE** — any round-37 fact. Its §5.2 `—` cells for `[A308]` and `[R146]` are **now closed** (§4.5) — not by editing V9, but by the Lead's re-check logs it asked for; and its §7 "no `n = 8, L = 12` number is quotable until a repaired module passes the gate" is **discharged** by `[A310]`.

### L10 `[R147]` — **REJECTED**: 2,609 lines, zero measurable rows (2,609 ls · `ca74da31ce4c`)

**WHAT IT CLAIMS.** `Round139`'s residual corridor: `rUsedUpTo = 1 ∧ 2 ≤ rev ∧ 10 ≤ N`, extended to `N = 12`, refuted or widened — with 268 theorems, 268 `#print axioms` lines, and chunked `decide` censuses over all 1,024 length-10 colour sequences.

**WHAT THE BYTES SAY — three measurements, mine.** (1) The lane's log `REJECTED_Round147_lane_memcap100.log` is **101 lines**: **100** `(kernel) excessive memory consumption detected` errors, then `maximum number of errors (100; from option maxErrors) reached, exiting`; the first error site is `:564` and the last `:855`, and the **first failing theorem is the first chunk lemma** `ch10_0_ok`. (2) The chunk structure is measured from source, not from prose: **32 chunk definitions `ch10_0 … ch10_31`, each holding exactly 32 sequences, 32 × 32 = 1,024** (python heredoc, disclosed), and each chunk theorem is `cases d <;> decide` over `okAtN d c 10` — a **10-step trajectory with list-built rank**. (3) The Lead's own gate run `REJECTED_Round147_lead_timeout420s_empty.log` is **0 bytes** (`d41d8cd98f00b204e9800998ecf8427e`): `lean -M1536 -DwarningAsError=true -DmaxErrors=3` under `timeout 420` returned `EXIT=124` at 7m00s with `user 18m30s` and **no output at all** `[转述: duration and exit code]` (`research/CAMPAIGN_STATE.md:7739`).

**WHAT THAT MEANS FOR THE AUDIT BLOCK.** The file's `#print axioms` block starts at `:2342`. The last error site is `:855`. **The audit block never ran**: 268 declarations, **0 measured rows**, so there is no axiom profile to report and no numeral to quote. Where `[A309]` at least *printed* 50 poisoned rows, `[R147]` printed **none** — a strictly cleaner rejection, and a less dangerous artifact, because nobody can mistake an empty log for a proof.

**LICENSES** — **nothing.** Not the corridor, not its shape, not even the difficulty of the target: the corridor cell is still empty, and a rejected file is **not** evidence that `Round139`'s window is hard. Its 2,609 lines are excluded from every Σ (§4.6), and round 38 adopted the companion rule: **a `REJECTED` file hands the next lane the *cell*, never the bytes** (`:7800`, rule 2).

### 2.1 The ten pairs, in one table

| lane | LICENSES (cite) | DOES NOT LICENSE (cite) |
| :--- | :--- | :--- |
| `[A310]` | `172/344/688/1376/2576` (`:676`–`:724`); doubling fails at `11→12` (`:756`); both `L=12` witnesses (`:764`, `:771`) | `n ≠ 8`; `L > 12`; any rate; the transport map; "breaks at L=11" prose (`:752`) |
| `[A311]` | uniform collapse `:118`; odd widths dead **universally** `:178`; live set `{2,4,6}` at `L=12` `:255`; `2752−2576=176` `:304` | `176` itself (bare `:310`, `:348`); per-`k` counts; `n ≠ 8`; asymptotics |
| `[BP151]` | exact sign-fiber counts, **no horizon** (`:335`, `:344`, `:373`); 0-ax witnesses (`:398`, `:404`) | B′ revival; `o(N)`; "retired is proved" (`:390` is a conjunction); any asymptotic |
| `[CI103]` | four measured band counts (`:204`–`:466`); 40 per-clause `t∈{4,5}` theorems (`:472` ff.); `ci103_enters_no_ledger` (`:578`) | completeness; BFS truth; global `min_t = 5`; family 19; any ledger entry |
| `[CI104]` | recurrence over `pred86` (`:220`); east slice **both halves** (`:343`); failure **witnessed** (`:424`) | family 17; the three obligations (`:163`, `:182`, `:199`); assembly; `no_drift` |
| `[R148]` | `¬ r148_blank_dominates` (`:301`); witness `12 > 11` at `N=56` (`:279`, `:284`); 4 thresholds `:158`–`:176` | global `∀ N` (`:373`, bare — and **false**); `∀ s : State`; any rate |
| `[GATE37]` | witness split, both directions; `MODULE` vs `RECORD` defect found; `numerator_is_not_denominator` | any math; the word `REJECTED` for a passing module; `WITNESS_PRESENT` completeness |
| `[F9C37]` | `2576`/`176` by a disjoint path; `exclusive(6)=176` with no interaction; the two `t=4` mechanisms | theorem status; its own bytes (**log absent**); the `a296_toBlock` uniformity; `t > 200` |
| `[D9]` | round-36 facts; a **verifiable** footer; the Σ refusal | any round-37 fact; its `—` cells (now closed, §4.5) |
| `[R147]` | **nothing** | everything, including its 268 declarations, its audit block, and any inference from its absence of output |

### 2.2 Verbatim signatures

```
[A310]  a310_cutFree8_L12 : (a296_cutFreeList 8 12).length = 2576                      -- :724
        a310_eight_doubling_breaks_at_L12 :
          ¬ ((a296_cutFreeList 8 12).length = 2 * (a296_cutFreeList 8 11).length)      -- :756
        a310_cutFree_witness_L12 :
          ∃ w : a296_Word 12, w ∈ a296_cutFreeList 8 12                                -- :764  (all-false)
        def a310_honesty_boundary : Prop := (5 closed counts) ∧ (doubling ≤ 11) ∧
          (¬ doubling at 12) ∧ (both L=12 witnesses)                                   -- :785 (BARE, PROVED :799)
[A311]  a311_matchAt_uniform_iff (p : Row) (k : Nat) :
          MatchAt k p p p p ↔ p.ev.length = k ∧ p.od.length = k ∧
            cnt ev = cnt od ∧ cnt ev + cnt od = k                                      -- :118
        a311_odd_widths_dead_every_word (m : Nat) {L} (w : a296_Word L) :
          ¬ matchAt (2*m+1) w                                                          -- :178
        a311_live_widths_eight : ∀ k, 1 ≤ k → k < 8 →
          ((∃ w : a296_Word 12, matchAt k w) ↔ k ∈ {2,4,6})                            -- :255
        a311_deficit_arithmetic : 2752 - 2576 = 176                                    -- :304
        def a311_deficit_count_identity : Prop := … 176                                -- :310 (BARE, never asserted)
[BP151] bp151_nonneg_count_even (m) : 2 * nonnegCount (2*m) = 2^(2*m) + C(2*m) m       -- :335
        bp151_nonneg_count_odd (m) : nonnegCount (2*m+1) = 2^(2*m)                     -- :344
        bp151_strict_positive_count : (∀ m, posCount (2m) + C(2m,m) = nonnegCount (2m))
                                       ∧ (∀ m, posCount (2m+1) = 2^(2m))               -- :373
[CI103] ci103_band0_count_measured : Nat := ci103_band0W_count + ci103_band0S_count     -- :197
        ci103_band0_count_measured_eq : ci103_band0_count_measured = 20                -- :206
        ci103_band0_all_hold_5 : ci103Band0Holds 5                                     -- :524
[CI104] ci104_band1_recurrence {t L : Int} {d} {c} (…) : …                             -- :220
        ci104_east_b1_step_open {t L : Int} {c} (…) : …                                -- :343
        ci104_enters_no_ledger : …                                                     -- :424 (proved NEGATIVE)
[R148]  def r148_blank_dominates : Prop :=
          ∀ (w : State), w ∈ r148_words_others → ∀ N, N ≤ r148_H →
            rUsedUpTo w N ≤ rUsedUpTo blank N                                           -- :273 (BARE, FALSE)
        r148_blank_value_at_56 : rUsedUpTo blank 56 = 11                               -- :279, 0 ax
        r148_tb_value_at_56    : rUsedUpTo tb    56 = 12                               -- :284, 0 ax
        r148_blank_dominates_refuted : ¬ r148_blank_dominates                          -- :301
        def r148_cross_word_global_open : Prop := (… ∀ N …)                            -- :373 (BARE)
```

---

## 3. LEAD_ERRATA

Four entries. The first two are the ones round 38's dispatch asked for; the last two are mine, found by reading bytes the Lead had already cited.

### E1 — the same failure, twice, and the lesson was recorded as the wrong kind of object

**What happened.** `Round147` is the campaign's **second** `REJECTED` and the second **by memory cap**. The first was `[A309]`, round 36: 256 words per `decide`, 24 memory errors, 181 s, `EXIT=1`. Round 37's P2 was the **re-dispatch of round 36's `MISSING` lane** — the same target, a fresh brief — and it died at **32** words per `decide`.

**Why "the lesson did not reach P2" is the wrong lesson.** Round 37's own record states the repair rule as a constant: "the lane chunked over `a296_allWords 6` — **exactly 64 words per `decide`** — … `A309` chunked 256 words per `decide` and died" (`research/CAMPAIGN_STATE.md:7670`). Read as a constant, **32 < 64 and should have passed**. It did not, because the cap sees a **product**: `(words per decide) × (trajectory length × rank work)`. `[A310]`'s 64-word chunks are over a **short transport**; `[R147]`'s 32-word chunks each evaluate a **10-step** trajectory with list-built rank (`posListOf`/`VofL`/`EofL`/`rofL`). Round 38 states it correctly (`:7741`, `:7799` rule 1) and adds the procedural half that would actually have saved the lane: **probe one chunk before writing the other 2,599 lines**.

**The honest verdict on the campaign, not on the lane.** Round 37 handed P1 the `A309` lesson in words ("chunk ≤ 64") and handed **P2 no chunk budget at all** — so P2 chose a number that is *smaller* than the known-good one and still fatal. The failure is **mine**: a lesson recorded as a constant is a lesson that transfers as a constant, and a constant that is one factor of a product is a lesson that has not been learned. It is the same shape as round 36's family error (`c = 10` paired with the wrong file) and round 37's (`CaseI88` for family 17): **the number was written down, the structure it depends on was not.** Forward rule, now in the record as a product and a probe: `(words) × (steps × work)`, one chunk measured first, the product printed in the brief.

**What this does not license.** `[R147]` is not evidence that the corridor is hard, and its 2,609 lines are not a near-miss: the file **never type-checked**, so no numeral, no axiom row and no witness exists. And the `MISSING` → `REJECTED` upgrade does not help the corridor: a delivered-then-rejected file is a different fact from a missing one, and the cell is **still empty**.

### E2 — round 37's four corrections of round 36, and which of them are now *measured* rather than *transferred*

Round 36's closeout sentence and the round-37 record's corrigenda table (`research/CAMPAIGN_STATE.md:7460`–`:7468`) correct four of my own round-36 numbers. They are reproduced here because a release body inherits them, and because **two of the four changed status this wake from `[转述]` to measured**:

| # | my round-36 sentence | what is true | status at this snapshot |
| :-: | :--- | :--- | :--- |
| C1 | "9 gated = 8 `PASS` + 1 `PASS_PARTIAL`" | **8 gated = 7 `PASS` + 1 `PASS_PARTIAL`**, + 1 `REJECTED` + 1 `MISSING` = **10**. My sentence summed to **11** and counted `PASS_PARTIAL` twice | **confirmed by recount.** And its twin is in round 38: `:7767` "the eight Lean lanes accepted" is **six** (§1.2, E4) |
| C2 | "Σ **117 theorems**" | **117 printed rows = 116 theorems + 1 `def`**: `[A308]`:155 prints `a308_honesty_boundary`, a `def : Prop` at `:144` | **measured**: the Lead's re-check log has **6** rows for 5 theorems (5 `[propext]`, 1 `[propext, Quot.sound]`, last row = the `def`). `thm = prints` is a heuristic; `[R148]` violates it the other way (26 prints / 24 theorems) |
| C3 | "6 axiom-free" across five Lean lanes | **77** = A308 0 + Round146 4 + BP150 2 + CaseI101 60 + CaseI102 11 | **measured**: 0/4/2 from `lead-recheck36/`, 60/11 from `round36/`, `grep -c 'does not depend on any axioms'` per log. `0+4+2+60+11 = 77` |
| C4 | "**zero** `Classical.choice` across the five Lean lanes" | **2**, both in `[CI102]` (`omega` over `Int`) | **measured**: per-log `grep -c Classical.choice` = 0, 0, 0, 0, **2**. Round 37 then added **16** more (BP151 12, CI104 4), which nobody predicted |

**What these four have in common, and it is worth naming in a release body.** C3 and C4 are one species: **a property measured on this wake's three modules, generalised to a Σ over five** — a total whose label covers more rows than the measurement did. C1 is a different species: **a partition written as a sum**. C2 is a third: **a count whose label names a different kind of object than the rows it counts**. Three species, one genus: **the label outruns the rows.** Every one of them was caught by re-reading bytes, never by re-reading the sentence.

### E3 — "round 37's record does not mention it" is false, and the record says so in bold

**What round 38 wrote.** `research/CAMPAIGN_STATE.md:7764`: "**`BP151` carries 12 `Classical.choice` rows** (`grep -c Classical.choice` = 12) and **round 37's record does not mention it**." The same claim is the second precondition for not tagging (`:7776`): "**`BP151`'s 12 `choice` rows were unreported for a whole round.** If I had tagged at the round-37 record's word, the tag would have shipped a table whose own choice column nobody had counted."

**What the round-37 record says.** `research/CAMPAIGN_STATE.md:7599`, in bold, in the P4 acceptance itself: "**`Classical.choice` = 12**, the highest on any B′-adjacent module this campaign has accepted, and every one of the twelve traces to the `Int`-`omega` iff lemmas (`bp151_Q_nonneg_iff`, `bp151_Q_pos_iff`, then the three fiber-sum rewrites) — **counted and reported, not smoothed over**." The number, the trace, and the disposition are all there, one paragraph above the sentence that denies them.

**Which makes the erratum worse, not better.** The choice count **was** reported; what was missing is that it was missing from round 37's *one-line* ledger (`:7727` names only `sorryAx`, `ofReduceBool`, `trustCompiler`, `axiom`, `private theorem`, `native_decide`), and the round-38 summary at `:7767` **does** fix that by printing "16 `Classical.choice` rows". So the fix is real and the diagnosis is wrong: the defect was **a summary field that did not include a column the row carried**, not a lane that hid a number. Recorded because a release body is about to be written from this reasoning, and "a lane reported choice only when asked" is a false accusation to carry into it.

### E4 — "the eight Lean lanes accepted" is six

`research/CAMPAIGN_STATE.md:7767`: "Across **the eight Lean lanes accepted**: zero `sorryAx`, … **16 `Classical.choice` rows**". Round 37 dispatched **7** Lean lanes (P1–P7) and accepted **6** (P2 rejected); the other three accepted lanes are F8 (tool), F9 (census), F10 (paper). **6 + 3 + 1 = 10.** `8` is not a count of anything in the ledger — it is the previous round's `8 gated` leaking into a sentence about a different partition, which is C1's genus **one round later, in the sentence that fixes C1**. The Σ itself is unaffected: the `16` is `12 + 4`, measured; the six Lean modules' totals are in §4.2 and the "eight" cannot be made to match them.

### 3.4 Record defects found this lane, **not** counted among the four

Arithmetic, archival or prose — none mathematical, none edited here.

| # | defect | measured | where |
| :-: | :--- | :--- | :--- |
| D1 | **Provenance conflict.** Round 37's record says of all six modules "**Gated by me on the bytes:** my own compile in *N* s"; round 38's archive README labels **four of the six `LANE`** (`A311`, `BP151`, `CI103`, `CI104`) and only `A310`/`R148` `LEAD` | The logs' **bytes cannot adjudicate**: a `#print axioms` dump records no compiler, no user, no md5. The `/tmp` mtimes (18:12–18:20) are consistent with either. **And it matters**, because round 38's own new rule says *a Σ may only sum `[L]` rows* — a rule whose input is an unverifiable label | `:7486`, `:7599`, `:7656`, `:7695` vs `round37/README.md`; §4.3 |
| D2 | **`[F9C37LOG]` absent.** The census log is cited by two documents and exists nowhere | 150 lines / md5 `714c7f60…` reported; `find` over the repo and `/tmp` for that digest → **no file**. Round 36's equivalent is on disk and byte-identical to its twin (`80223cc3…`) | `F9_ROUND37.md:459`, `:7504`; §0.3 |
| D3 | **A `REJECTED` verdict in the log's file name.** The two `Round147` logs are named `REJECTED_Round147_…`, so a consumer that greps for a verdict reads the name and not the bytes | 101 lines / 100 memory errors / 1 `maxErrors`; 0 bytes / md5 `d41d8cd9…`. The naming is honest and the verdict is right; but a filename is not a measurement, and this campaign has already published one verdict that a *missing* file produced (F8's `REJECTED` = `NO_DECLARATION`) | `round37/`; §2 L10, §2 L7 |
| D4 | **Three non-audit lines in a gate log.** `gate_CaseI103…log` opens with `10`, `10`, `20` — the lane's own count echo — so the log has **59 lines for 56 audit rows** | 59 / 56, measured; the three lines are the first three. A `grep -c` on that log over-counts rows by 3 unless it is anchored on the row shape | §SELF-MEASURE command 4 |
| D5 | **`thm ≠ prints` in two accepted modules, in opposite directions.** `[R148]`: 24 theorems / 26 prints (two honest `def : Prop` prints). `[A310]`: 134 / 134, and it does **not** print its own `def : Prop` | `grep -cE '^(private |protected )?(theorem|lemma) '` vs `grep -c '^#print axioms'`. Neither direction is a defect; a Σ that equates them is | §0.2; E2 C2 |
| D6 | **A docstring that contradicts its own theorem's name.** `[A310]`:752 says the doubling law "BREAKS at `L = 11`"; the theorem is `…_breaks_at_L12` (`:756`) and the step is `11 → 12` | measured from the two lines. Recorded, not fixed: fixing a word would change an accepted md5 | §2 L1 |
| D7 | **The record is untracked.** Round 38 notes `research/CAMPAIGN_STATE.md` is `??` in `git status` — a 7,805-line campaign record living only in the working tree | `[转述]` from `:7733`; not re-run by this lane (no `git` write, and `git status` is a read I did not make) | `:7733` |

D1–D4 are the release-relevant ones. D1 is new in kind: the campaign has spent two rounds fixing *whether* a log exists and has now introduced a rule that depends on *who ran it*, a property no log byte records.

---

## 4. Σ appendix

### 4.1 Method

```
lines   : wc -l <module>                                      # 实测
bytes   : stat -c%s <module>                                  # 实测
md5     : md5sum <module>                                     # 实测
thm     : grep -cE '^(private |protected )?(theorem|lemma) ' <module>
prints  : grep -c '^#print axioms' <module>
def:Prop: grep -cE '^\s*(noncomputable )?def +[A-Za-z0-9_]+.*: *Prop' <module>
rows    : grep -cE "^'[^']+' (does not depend on any axioms|depends on axioms:)" <log>
zero-ax : grep -c  'does not depend on any axioms' <log>
choice  : grep -c  'Classical.choice' <log>
sorry   : grep -c  'sorryAx' <log>
split   : grep -oE 'axioms: \[[^]]*\]|does not depend on any axioms' <log> | sort | uniq -c
```

Module-side counts are mine. Log-side counts are only as good as the log, and the log is only as good as its **provenance label** — which, per D1, no byte records. Every log cited has an md5 in §SELF-MEASURE, so a reader can at least confirm I read the bytes that are on disk now.

### 4.2 Table A — the six accepted `.lean` modules, every cell measured

| key | lines | bytes | thm | prints | `[]` | dep | `choice` | `sorryAx` | prov |
| :--- | -: | -: | -: | -: | -: | -: | -: | -: | :-: |
| `[A310]` | 964 | 59,188 | 134 | 134 | 0 | 134 | 0 | 0 | `[L]` |
| `[A311]` | 426 | 18,963 | 29 | 29 | 12 | 17 | 0 | 0 | `[LN]` |
| `[BP151]` | 448 | 22,162 | 23 | 23 | 2 | 21 | 12 | 0 | `[LN]` |
| `[CI103]` | 646 | 34,444 | 56 | 56 | 52 | 4 | 0 | 0 | `[LN]` |
| `[CI104]` | 456 | 23,216 | 15 | 15 | 8 | 7 | 4 | 0 | `[LN]` |
| `[R148]` | 405 | 18,002 | 24 | 26 | 18 | 8 | 0 | 0 | `[L]` |
| **Σ(6 of 6)** | **3,345** | **175,975** | **281** | **283** | **92** | **191** | **16** | **0** | mixed |

Arithmetic, checked: `964+426+448+646+456+405 = 3,345`; `59,188+18,963+22,162+34,444+23,216+18,002 = 175,975`; `134+29+23+56+15+24 = 281`; `134+29+23+56+15+26 = 283`; `0+12+2+52+8+18 = 92`; `134+17+21+4+7+8 = 191`; **`92 + 191 = 283`** (row-wise closure); `choice 16 = 12 + 4`. **This Σ is legal as a *campaign* Σ because every cell was measured in this pass, and it is printed beside its domain `(6 of 6)` so that no cell can be quoted as the round.**

### 4.3 Table B — the same six rows, `[L]` only: the release-legal Σ

Under round 38's adopted rule (`:7801` rule 3, "a `Σ` may only sum `[L]` rows"), the only release-grade sum over accepted modules is:

| domain | lines | bytes | thm | prints | `[]` | dep | `choice` | `sorryAx` |
| :--- | -: | -: | -: | -: | -: | -: | -: | -: |
| `[A310]` + `[R148]`, **2 of 6** | **1,369** | **77,190** | **158** | **160** | **18** | **142** | **0** | **0** |

`964+405 = 1,369`; `59,188+18,002 = 77,190`; `134+24 = 158`; `134+26 = 160`; `0+18 = 18`; `134+8 = 142`; **`18 + 142 = 160`**. And the refusal that follows from it, printed as its own cell:

> **`Σ(6 of 6, axiom columns)` → REFUSED (mixed provenance).** Four of the six accepted modules are `[LN]`. Their numbers are measured and printed in Table A; they may **not** enter a release Σ. This is not a claim that the lane logs are wrong — it is a claim that the campaign's own rule cannot distinguish them, and a release body may not print a sum whose weakest input is a label.

### 4.4 Table C — the four release-gate logs, read

Round 36 named three `v0.3.1` gate items; round 37 added the `A309` repair as the fourth. All four logs exist and I read all four — the first three from `research/gate-logs-2026-12-10-lead-recheck36/` (**created in round 37 precisely because** round 36's own archive held no compile of `A308`'s or `Round146`'s accepted bytes), the fourth from `round37/`.

| gate item | module | log md5 | rows | `[]` | dep | `choice` | `sorryAx` | prov |
| :--- | :--- | :--- | -: | -: | -: | -: | -: | :-: |
| `L = 1` refutation is kernel | `[A308]` | `ade4c7dd0d3a` | 6 | 0 | 6 | 0 | 0 | `[L]` |
| Front C ladder not self-capped | `[R146]` | `5855c78b5c3c` | 13 | 4 | 9 | 0 | 0 | `[L]` |
| B′ half-mass identity | `[BP150]` | `2f44f8a1875d` | 16 | 2 | 14 | 0 | 0 | `[L]` |
| `n = 8` obstruction is kernel | `[A310]` | `9e36955a2ce9` | 134 | 0 | 134 | 0 | 0 | `[L]` |
| **Σ(4 of 4)** | — | — | **169** | **6** | **163** | **0** | **0** | `[L]` |

`6+13+16+134 = 169`; `0+4+2+0 = 6`; `6+9+14+134 = 163`; **`6 + 163 = 169`**. The four gate module bytes are **unchanged** since V9 cited them: `[A308]` `33b879a4b94a…`/179 ls/8,575 B, `[R146]` `808977a97e3e…`/358/15,755, `[BP150]` `11002159bd9f…`/390/17,526, `[A310]` `75b2d32d5ce5…`/964/59,188 — all four re-digested this wake and equal to their round-36/37 citations, which is the one thing a release body needs from a paper lane: **the gate did not move.**

**Table C is what a release body *may cite today*; §5.2's `—` column is what it may cite *from its own pass*.** The two differ by exactly one compile per row, and that difference is the entire contents of §5.5 — not a doubt about these four rows, but the campaign's own rule that a Σ belongs to the pass that writes it. Both readings are printed so that neither can be mistaken for the other, and Table C is the one a reader should prefer when asking *are these numbers right*; §5.2 is the one that governs *may this ship*.

### 4.5 Round 36's refused Σ, now closed — by the archive V9 asked for, not by an edit

V9 §5.2 printed `—` in ten cells for `[A308]` and `[R146]` and refused the axiom Σ over five modules. The Lead's `lead-recheck36/` logs (17:52–17:58) answer every one of those cells. Combined with round 36's own archive for the other three:

| module | lines | bytes | thm | prints | `[]` | dep | `choice` | `sorryAx` |
| :--- | -: | -: | -: | -: | -: | -: | -: | -: |
| `[A308]` | 179 | 8,575 | 5 | 6 | 0 | 6 | 0 | 0 |
| `[R146]` | 358 | 15,755 | 13 | 13 | 4 | 9 | 0 | 0 |
| `[BP150]` | 390 | 17,526 | 16 | 16 | 2 | 14 | 0 | 0 |
| `[CI101]` | 439 | 23,186 | 68 | 68 | 60 | 8 | 0 | 0 |
| `[CI102]` | 313 | 14,939 | 14 | 14 | 11 | 3 | 2 | 0 |
| **Σ(5 of 5)** | **1,679** | **79,981** | **116** | **117** | **77** | **40** | **2** | **0** |

`179+358+390+439+313 = 1,679`; `8,575+15,755+17,526+23,186+14,939 = 79,981`; `5+13+16+68+14 = 116`; `6+13+16+68+14 = 117`; `0+4+2+60+11 = 77`; `6+9+14+8+3 = 40`; **`77 + 40 = 117`**. **The corrected round-36 ledger — "117 printed rows / 116 theorems / 77 axiom-free / 2 `choice` / 0 `sorryAx`" (`:7482`) — is now fully measured and exactly right in all five cells**, including the two V9 could not measure. The `[A308]` log also settles C2 by construction: six rows, five theorems, the sixth row naming a `def : Prop`.

### 4.6 What refuses, and why — three distinct refusals, never one blur

| Σ attempted | verdict | reason |
| :--- | :--- | :--- |
| six accepted modules, metadata (lines/bytes/thm/prints) | **PRINTED** `3,345 / 175,975 / 281 / 283` | every cell measured this pass from bytes |
| six accepted modules, axiom columns | **PRINTED** `92 / 191 / 16 / 0`, domain `(6 of 6)` | every cell measured this pass from a log on disk |
| the same, restricted to `[L]` | **PRINTED** `160 / 18 / 142 / 0 / 0`, domain `(2 of 6)` | the release-legal sum |
| **ten lanes (all rows, including `[F9C37]`)** | **`Σ REFUSED (unmeasured input)`** | `[F9C37LOG]` is absent: the `[E]` row has no bytes, so the domain cannot be closed |
| **the release pass of §5** | **`Σ REFUSED (unmeasured input)`** | the release pass **compiled nothing**; its four gate cells are `—` by construction (§5.2) |
| `A309`, `[R147]` | **excluded, not refused** | their axiom columns are **invalid**, not unmeasured; a rejected file is a non-row (§1.3) |
| `[R147]`'s 268 declarations | **excluded** | 0 audit rows were emitted; nothing to sum |

The two refusals are named separately because they are different facts: one is a **missing artifact** (`[F9C37LOG]`), the other is a **missing pass** (§5). Neither is repaired by printing the number that would have filled it, and neither is softened by printing a Σ and footnoting it.

---

## 5. `v0.3.1` — release body, **DRAFT, NOT PUBLISHED**

This is a **draft for the release pass to overwrite from its own logs**. Nothing below was published, tagged or deposited, and §5.4 says so in the body itself rather than only here.

### 5.1 Title and one paragraph

> **Langton's Ant — `v0.3.1`: kernel-checked finite censuses, a refuted dominance conjecture, and no closed front**
>
> This release records what four gate items and six new modules actually prove in Lean 4: the `L = 1` refutation of the uniform-transport counting obligation is a kernel theorem (`A308`, 6/6 audit rows); Front C's rank ladder is proved to `k ≤ 24` at `N ≤ 120` instead of stopping at its self-imposed `k ≤ 8` (`Round146`, 13/13); Front B′'s retired port quantity has an exact division-free half-mass identity (`BP150`, 16/16); and the `n = 8` doubling obstruction is kernel, `|cutFree 8 12| = 2576` with the break at the step `11 → 12` (`A310`, 134/134). Around them: **`blank` is not extremal** — the finite dominance conjecture is **refuted** by kernel witness at `(twoBlack, 56)` (`Round148`); the `k = 6` width mechanism is a universal parity theorem and `2752 − 2576 = 176` is `Nat` arithmetic (`A311`); family 19's band 0 is closed **per clause**, 20 clauses at `t = 4` and 20 at `t = 5` (`CaseI103`); family 17's band-1 recurrence composes and its east slice proves its own closure **fails** (`CaseI104`); and B′'s sign fibers are counted exactly for all `m`, with no horizon hypothesis (`BP151`). **No front closes. No family is proved.** Two modules were rejected for the same reason in two consecutive rounds — `A309` and `Round147` — and neither contributes a numeral to anything here.

### 5.2 The gate table, with `—` in the column the body does not own

Values **copied** from the record; each row's number is the row's, and the `release pass` column is the one that decides whether this table may be shipped.

| gate item | module | printed | `[]` | `choice` | `sorryAx` | log I read | prov | **release-pass compile** |
| :--- | :--- | -: | -: | -: | -: | :--- | :-: | :-: |
| `L = 1` refutation is kernel | `A308` | **6/6** | 0 | 0 | 0 | `lead-recheck36/gate_A308…log` | `[L]` | **—** |
| Front C ladder not self-capped | `Round146` | **13/13** | 4 | 0 | 0 | `lead-recheck36/gate_Round146…log` | `[L]` | **—** |
| B′ half-mass identity | `BP150` | **16/16** | 2 | 0 | 0 | `lead-recheck36/gate_BP150…log` | `[L]` | **—** |
| `n = 8` obstruction is kernel | `A310` | **134/134** | 0 | 0 | 0 | `round37/gate_A310…log` | `[L]` | **—** |
| **Σ** | — | **Σ REFUSED (unmeasured input)** | — | — | — | — | — | **— ×4** |

**Why every gate cell is `—` in the last column and the Σ refuses, even though the four numbers are right.** The numbers are **copied from logs I read**, and their module bytes are unchanged (§4.4). But the campaign's rule — adopted in round 38 and enforced by V9's refusal before that — is that *a Σ may contain only rows measured in the same pass that writes the sentence*. **This pass compiled nothing.** So the draft carries the four numbers as `[转述: log]`, not as measurements of a release pass, and its Σ prints `Σ REFUSED (unmeasured input)` until one Lead pass recompiles the four items, writes this table from that pass's logs, and replaces the four `—` with four log rows. That single pass is the whole precondition; it is cheap, and §5.5 is its checklist.

### 5.3 The three sentences the body may not bend

1. **No front closes, and no family is proved.** Not "closed for `n = 5`": `n = 5` is a finite census (`[A304]`, `[A310]`), not a front. Not "family 19 is essentially done": `min_t = 5` is a property of an **extrapolated, non-BFS-cross-checked** candidate table (`[CI101]`, `[CI103]`, `[F9C37]`), and `[CI103]`'s own `ci103_enters_no_ledger` proves it is not ledger truth. Families 16, 17, 18, 19, 20 are **all unproved**.
2. **`A309` is `REJECTED`, and `Round147` is `REJECTED`.** Both are named in the body, with their cause and their consequence: `A309` ran the kernel out of memory 100 times at 256-word chunks and left 50 printed rows with 8 literal `sorryAx`; `Round147` ran it out of memory 100 times at 32-word chunks × 10-step trajectories and emitted **no** audit row at all. **No numeral from either is quotable**, and the `n = 8, L > 12` and rank-1-corridor cells stay **empty**.
3. **The `43/64` line inherits an assumption.** `2576` is exact **given** `a296_toBlock = (r,r,r,r)` — four identical rows — and **nothing in this campaign derives that transport from an ant trajectory**. That sentence has been true since `A296`; a release that omits it is marketing.

### 5.4 Identifiers, unchanged

**Concept DOI `10.5281/zenodo.24973140`** and **version DOI `10.5281/zenodo.25035696`** are **UNCHANGED** — neither re-minted, neither re-versioned, and no new Zenodo record was created. `v0.3.1` is **not tagged**; `v0.3.0`'s immutable tag and its record stand as they are. The body must say **"no GitHub Release, no Zenodo deposit, this draft"** in the body text, because a Zenodo DOI in a draft reads as a claim that something was deposited.

### 5.5 The release pass's checklist (five lines, all mechanical)

1. `bash scripts/gate_one.sh <dir> <File.lean>` for `A308`, `Round146`, `BP150`, `A310`, **writing into a fresh `research/gate-logs-2026-12-11-release311/`**, with the md5 of each `.lean` recorded beside its log.
2. Re-measure the four printed-row counts in **both** emitted `#print axioms` forms (§4.1 `rows` and `split`), and print `thm` next to `prints` for each — `A308` and `R148` both break `thm = prints`, in opposite directions.
3. Replace all four `—` in §5.2 with the log rows; then, and only then, replace `Σ REFUSED (unmeasured input)` with `Σ(4 of 4)`.
4. If any of the four fails, **the release does not ship**, and the body says which row failed — a release body is a Σ, and a Σ over a `—` is what this document exists to prevent.
5. Do **not** re-derive the six module rows from lane logs to fill the table; if a module row is wanted in the body, compile it in the same pass or leave it out.

---

## 6. One licensed sentence

The following is the **only** sentence in this document offered as an externally quotable conclusion from round 37. Everything in §2 is conditional on its stated hypotheses and on the reader accepting the kernel; nothing in §3, §4, §5 or §7 is included, and **no numeral of `[R147]` or `[A309]` appears in it**.

> In round 37 the uniform-transport census at `n = 8` became kernel — `(a296_cutFreeList 8 12).length = 2576` (`A310:724`), with the doubling law `|cutFree 8 L+1| = 2·|cutFree 8 L|` proved through `L = 11` and refuted at the step `11 → 12` (`A310:745`, `:756`) — and, independently, the campaign's natural Front-C shortcut was refuted by kernel witness: `¬ r148_blank_dominates` (`Round148:301`), where `r148_blank_dominates` is the proposition that the blank word's `rUsedUpTo` dominates each of `singleBlack (0,0)`, `twoBlack` and `twoBlackDiag` for every `N ≤ 120`, false because `rUsedUpTo twoBlack 56 = 12 > 11 = rUsedUpTo blank 56` (`Round148:279`, `:284`).

**Trust note, stated because the sentence must be quotable without it.** Both halves rest on a `[L]` log I read (`gate_A310…log`, 134 rows, md5 `9e36955a2ce9…`; `gate_Round148…log`, 26 rows, md5 `9ea2849e73ea…`), **and** on an independent computation: `2576` on three code-disjoint enumerations plus the kernel's ruling, and `¬ r148_blank_dominates` on the Lead's `/tmp` probe of the same definitions. The `A310` half has **zero** axiom-free rows (`[propext]` × 131, `[propext, Quot.sound]` × 3); the `Round148` half's witness leaves `:279` and `:284` are **0 axioms**, while the refutation itself is `[propext, Quot.sound]` through `∧`-intro and `omega`. A reader who requires a same-pass compile must treat both halves as `PASS (log, round 37) pending §5.5`, and that is the only qualification either half needs.

**What the sentence does not say, explicitly.** It does **not** say any front is closed or any family proved. It does **not** say `2576` holds without the uniform transport `a296_toBlock = (r,r,r,r)` — the sentence is about `a296_cutFreeList 8 12`, which is defined **under** that transport. It does **not** say anything at `n ≠ 8`, at `L > 12`, or asymptotically. It does **not** say `blank` is the *worst* word (it is not) or that the rank ladder bounds every word (it does not). It does **not** say the global `∀ N` dominance statement is refuted **by this theorem** — a bounded refutation and a global one are different objects, and although the global one is also false, no theorem in the campaign states it. It is two statements about finite censuses at named widths and named horizons, and nothing else.

---

## 7. UNVERIFIED — what round 37 did **not** settle, and what round 38 cannot inherit

- **`Round147` and `Round139`'s corridor.** `REJECTED` (§2 L10). The cell is **empty**, no numeral is quotable, and the corridor's difficulty is **unknown** — a rejected file is not evidence either way. Round 38's P1 owns the **cell**, not the bytes.
- **`[F9C37LOG]`'s bytes** (§0.3) — absent from disk; the digest is `[转述]`. Consequently the `n = 8` table's second route, `exclusive(6) = 176`, and `FAM19_PARTITION` are, for this document, **reported numbers**, not measured ones; only `2576` is rescued, by `[A310]`'s kernel.
- **A `[L]` compile of `A311`, `BP151`, `CI103`, `CI104`.** Their axiom rows are measured (§4.2) but their **provenance** is contested (D1) and their logs are `[LN]`. Under the rule adopted this round, they cannot enter a release Σ.
- **`A311`'s `176`.** Bare (`:310`, `:348`). `A310`'s `.olean` now exists (471,344 B, 18:19), so the identity is closable **by instantiation** — nobody has closed it yet.
- **Families 16, 17, 18, 19, 20 — all unproved.** `[CI103]` is a candidate table's band 0; `[CI104]` is one slice of one family's band 1 and proves its own closure fails. `min_t = 5` remains a property of an extrapolated table, and `[F9-37]`'s geometry path putting it at `4` is `[E]`.
- **`r148_cross_word_global_open`** (`:373`) — bare, and **false**; no theorem states its negation.
- **`r146_blank_unbounded_open`** — bare, and now more isolated: `[R148]` shows the per-word ladder on `blank` does not extend to dominance, so no ladder argument can be lifted to other words as it stands.
- **`BP151`'s 12 `choice` rows** — measured, disclosed, and **not** removable by rewriting: they come from `Int`-`omega` division, the same mechanism as `[CI102]`'s 2 and `[CI104]`'s 4.
- **The transport assumption** — `a296_toBlock = (r,r,r,r)` — undischarged, and it is the single sentence that carries every Front-A number.
- **`research/CAMPAIGN_STATE.md` is untracked in git** (D7, `[转述]`): the entire campaign record lives only in the working tree. Not a mathematical gap; a single-point-of-failure that a release would make permanent.
- **Daytona**: fourteenth consecutive zero-new-data round (`:7803` `[转述]`); not cited as a result anywhere above.

---

## 8. Publication status — **NOT-PUBLISHED**, and the reason is a fact, not a schedule

**Nothing was published this round. No GitHub Release. No Zenodo deposit. No tag. No DOI minted or re-versioned.** Concept DOI `10.5281/zenodo.24973140` and version DOI `10.5281/zenodo.25035696` are **unchanged** and remain the current pointers to `v0.3.0`'s record.

The reason, written as the fact it is:

1. **`Round147` was judged `REJECTED` in this same wake, hours before this document** — 2,609 lines, 100 memory-cap errors, a 420 s gate run with an empty log, **zero** audit rows. A release note written today would have to name a rejection it had not yet diagnosed in public, and the honest number of lanes it could report on is nine of ten. Publishing a release body in the same hour as its own last lane's rejection is how `v0.3.0` acquired an immutable tag around a wrong framing that the mutable body could not fix.
2. **The Front-C corridor cell has no kernel basis at all.** It was `MISSING` in round 36 and it is `REJECTED` in round 37; the rank-1 window at `N = 10/11/12` has **no theorem, no witness and no count** behind it. A `v0.3.1` body would either omit the cell (and look complete) or describe it in prose (and be a claim no kernel supports).
3. **The four gate rows are `[L]` logs from a *previous* pass**, and the campaign's own rule forbids a Σ over rows not measured in the pass that writes the sentence. §5.2 prints all four `—` in the column that matters and its Σ refuses. One recompile pass closes this; until it runs, a Release would ship a table whose sum the campaign has already decided is illegal.
4. **Four of the six accepted modules have no `[L]` compile** (D1), and `BP151` alone carries 12 `choice` rows — measured here for the first time, and not something to discover *after* a tag.

A release is a Σ. This round produced the settlement, the errata, and the body **draft** — including its own refusal — and deliberately not the artifact. `v0.3.1` ships when §5.5 runs and the four `—` are gone; the deliverable of *this* lane is that the ship cannot leave with a `—` in it.

---

## SELF-MEASURE

Every number in this document that is not marked `[转述]` came from one of the twelve commands below, run against the working tree at `2026-12-10 19:00–19:03 +08:00`. Outputs are verbatim except for column alignment.

**1 — module bytes, the six accepted plus the rejected one**

```
$ for f in …/A310…lean …/A311…lean …/BP151…lean …/CI103…lean …/CI104…lean …/R148…lean …/R147…lean; do
    printf "%s | "; wc -l < "$f"; stat -c%s "$f"; md5sum "$f"; done
A310CutFreeEightTwelveRepair.lean              | 964 ls | 59188 B | 75b2d32d5ce55c88509494b74597acf8
A311CutFreeEightDeficitStructure.lean          | 426 ls | 18963 B | a7b630f32e4748e1f623824cfb25b338
BP151VoltageSignCountExact.lean                | 448 ls | 22162 B | 20068809a43df27331d1204850e677bc
CaseI103Family19Band0PerClause.lean            | 646 ls | 34444 B | 087d2c1e38900667f7f5d1af094d9b7b
CaseI104Family17AssemblyObligation.lean        | 456 ls | 23216 B | 6ae247528f691f1d2a892ad003374cd9
Round148RankUsedCrossWordThresholds.lean       | 405 ls | 18002 B | f8ba8350e702d812ceb18d900b781945
Round147UnicyclicRankOneWindow.lean            | 2609 ls | 636455 B | ca74da31ce4cbcae707c372fbccb7fec
```

**2 — the four release-gate module bytes, unchanged since their citations**

```
A308CutFreeLOneMinimalRefutation.lean   ln=179  B=8575   md5=33b879a4b94a064f3d2531f9f35396c8
Round146RankUsedPrefixLadder.lean       ln=358  B=15755  md5=808977a97e3e5f14ab78d5c91db092f4
BP150VoltageHalfMassIdentity.lean       ln=390  B=17526  md5=11002159bd9fec1079b51a51d166a536
A310CutFreeEightTwelveRepair.lean       ln=964  B=59188  md5=75b2d32d5ce55c88509494b74597acf8
```

**3 — theorem / print / `def : Prop` counts per module**

```
$ for m in <six modules>; do grep -cE '^(private |protected )?(theorem|lemma) ' $m;
    grep -c '^#print axioms' $m; grep -cE '^\s*(noncomputable )?def +[A-Za-z0-9_]+.*: *Prop' $m; done
A310CutFreeEightTwelveRepair.lean        thm=134 prints=134 defProp=1 printAny=135
A311CutFreeEightDeficitStructure.lean    thm=29  prints=29  defProp=4 printAny=30
BP151VoltageSignCountExact.lean          thm=23  prints=23  defProp=0 printAny=24
CaseI103Family19Band0PerClause.lean      thm=56  prints=56  defProp=1 printAny=56
CaseI104Family17AssemblyObligation.lean  thm=15  prints=15  defProp=4 printAny=15
Round148RankUsedCrossWordThresholds.lean thm=24  prints=26  defProp=2 printAny=27
Round147UnicyclicRankOneWindow.lean      thm=268 prints=268 (#print block starts :2342)
```
`printAny` counts the phrase anywhere, which is why `A310` shows 135 and `A311` 30: the extra occurrence is a docstring (`A310:22`, `A311:22`). `[R148]`'s 26 prints = 24 theorems + `r148_blank_dominates` (`:273`) + `r148_cross_word_global_open` (`:373`).

**4 — gate-log audit rows, axiom split, `choice`, `sorryAx`, memory caps**

```
$ for l in research/gate-logs-2026-12-10-round37/gate_*.log /tmp/gate_CaseI103…log; do
    printf "ln=%s rows=%s zero=%s dep=%s choice=%s sorry=%s memcap=%s"; done
gate_A310CutFreeEightTwelveRepair.log         ln=134 rows=134 zero=0  dep=134 choice=0  sorry=0 memcap=0
gate_A311CutFreeEightDeficitStructure.log     ln=29  rows=29  zero=12 dep=17  choice=0  sorry=0 memcap=0
gate_BP151VoltageSignCountExact.log           ln=23  rows=23  zero=2  dep=21  choice=12 sorry=0 memcap=0
gate_CaseI103Family19Band0PerClause.log       ln=59  rows=56  zero=52 dep=4   choice=0  sorry=0 memcap=0
gate_CaseI104Family17AssemblyObligation.log   ln=15  rows=15  zero=8  dep=7   choice=4  sorry=0 memcap=0
gate_Round148RankUsedCrossWordThresholds.log  ln=26  rows=26  zero=18 dep=8   choice=0  sorry=0 memcap=0

$ grep -oE 'axioms: \[[^]]*\]|does not depend on any axioms' <log> | sort | uniq -c
A310     131 [propext]      3 [propext, Quot.sound]
A311       1 [propext]     16 [propext, Quot.sound]      12 does-not-depend
BP151      3 [propext]      6 [propext, Quot.sound]      12 [propext, Classical.choice, Quot.sound]   2 does-not-depend
CI103      2 [propext]      2 [propext, Quot.sound]      52 does-not-depend
CI104      1 [propext]      2 [propext, Quot.sound]       4 [propext, Classical.choice, Quot.sound]   8 does-not-depend
R148                          8 [propext, Quot.sound]    18 does-not-depend
```
`CI103`'s extra three lines (the non-audit `10 / 10 / 20` echo) are why its `ln=59` but `rows=56` — D4. Every `zero + dep` closes on its row.

**5 — the `REJECTED` logs**

```
$ wc -l research/gate-logs-2026-12-10-round37/REJECTED_Round147_lane_memcap100.log
101
$ grep -c 'excessive memory consumption detected' <same file>
100
$ grep -oE '^Round147[^:]*:[0-9]+' <same file> | cut -d: -f2 | sort -n | sed -n '1p;$p'
564
855
$ tail -1 <same file>
Round147UnicyclicRankOneWindow.lean:855:2: error: maximum number of errors (100; from option `maxErrors`) reached, exiting
$ md5sum research/gate-logs-2026-12-10-round37/REJECTED_Round147_*.log
0828fe73c0fb39b01f73ef8775e79a4f  REJECTED_Round147_lane_memcap100.log
d41d8cd98f00b204e9800998ecf8427e  REJECTED_Round147_lead_timeout420s_empty.log   # 0 bytes
$ grep -n '^#print axioms' Round147UnicyclicRankOneWindow.lean | head -1
2342:#print axioms LangtonsAnt.Round147.subP_injective
```
`d41d8cd98f00b204e9800998ecf8427e` is the md5 of the **empty string** — the Lead's 420 s run produced nothing, and the file is kept as that evidence.

**6 — `[R147]`'s chunk structure, measured from source (python heredoc #1, disclosed)**

```
chunk sizes (first blocks): [32, 32, 32, 32, 32, 32, 32, 32]
chunks: 32
total sequences: 1024
# independent greps: 32 `def ch10_*`, 268 `#print axioms` lines, 268 theorem/lemma decls, 254 `decide`
```
32 × 32 = 1,024 = the complete length-10 colour sequence set, each chunk `cases d <;> decide` over a 10-step trajectory — the product that killed it.

**7 — round-36 logs re-measured (closing V9's `—`)**

```
$ for l in research/gate-logs-2026-12-10-lead-recheck36/gate_*.log; do rows/zero/choice/sorry; done
gate_A308CutFreeLOneMinimalRefutation.log   ln=6  rows=6  zero=0 dep=6  choice=0 sorry=0  md5=ade4c7dd0d3a…
gate_BP150VoltageHalfMassIdentity.log       ln=16 rows=16 zero=2 dep=14 choice=0 sorry=0  md5=2f44f8a1875d…
gate_Round146RankUsedPrefixLadder.log       ln=13 rows=13 zero=4 dep=9  choice=0 sorry=0  md5=5855c78b5c3c…

$ for l in research/gate-logs-2026-12-10-round36/*.lean.log; do rows/zero/choice/sorry; done
A308CutFreeLOneMinimalRefutation.lean.log    ln=11 rows=0  zero=0  choice=0 sorry=0     # pre-fix FAILED compile
A309CutFreeEightObstruction.lean.log         ln=98 rows=50 zero=2  choice=0 sorry=8     # REJECTED
BP150VoltageHalfMassIdentity.lean.log        ln=16 rows=16 zero=2  choice=0 sorry=0
CaseI101Family19Band23KernelSweep.lean.log   ln=68 rows=68 zero=60 choice=0 sorry=0
CaseI102Family18Band1Assembly.lean.log       ln=14 rows=14 zero=11 choice=2 sorry=0
Round146RankUsedPrefixLadder.lean.log        ln=0  rows=0  zero=0  choice=0 sorry=0     # 0 bytes
```
This is the whole basis of §4.5, and it independently confirms E2's C3/C4: `0+4+2+60+11 = 77`, `choice = 0,0,0,0,2`.

**8 — the two tools, the census script, the predecessor**

```
scripts/gate_round37.py             ln=5102 B=242663 md5=9efeb330701d5738e86cecbfb59ec52e
research/GATE_TOOL_ROUND37.md       ln=562  B=33837  md5=39f32e4b3f3b89cf507ed8d0aac6a611
scripts/fam_census_round37.py       ln=1796 B=74318  md5=fec90a4129e6aed05b2d9f7f15175236
research/F9_ROUND37.md              ln=574  B=30531  md5=19160185e80d9e24f13708720ddf6d4e
research/PREPRINT_V11_DELTA_V9.md   ln=403  B=50887  md5=7f00fd30c9954187916b8bc555e46b7a
$ head -n -3 research/PREPRINT_V11_DELTA_V9.md | md5sum
803fed996063cfcb124c734cf65fc79e  -
```
The last line confirms `[D9]`'s footer claim exactly.

**9 — the missing census log (`[F9C37LOG]`), searched three ways, found zero times**

```
$ grep -rn '714c7f60' research/ scripts/
research/CAMPAIGN_STATE.md:7504:… md5 `714c7f60f78f5968d3451cdfac2eb6a5`, the lane's archived digest…
research/F9_ROUND37.md:459:<md5>: 714c7f60f78f5968d3451cdfac2eb6a5   150 lines   (both runs)
$ find . -name '*.log' -newermt '2026-12-10 17:30' | xargs md5sum | grep '^714c7f60'
NO FILE WITH THAT DIGEST FOUND
$ find . /tmp -name '*census_round37*log*'
(no match)
```
Two documents cite it; no bytes. This is the `—` of §0.3 and the reason for `Σ REFUSED (unmeasured input)` in §4.6.

**10 — archive integrity: the five archived logs are byte-copies of the lanes' `/tmp` logs**

```
$ for p in A310… A311… BP151… CaseI104… Round148…; do cmp -s /tmp/gate_$p.log research/…/gate_$p.log && echo IDENTICAL; done
IDENTICAL   ×5     (and CaseI103: IDENTICAL)
$ md5sum research/gate-logs-2026-12-10-round37/*.log
9e36955a2ce914cc5a2d3a6d4746ae96  gate_A310CutFreeEightTwelveRepair.log
b744fa1c6206be92f83980800626f4a7  gate_A311CutFreeEightDeficitStructure.log
80bdd90eaf6d46a765a1b19d244147ad  gate_BP151VoltageSignCountExact.log
58a80bf16909857db13a721b31f7d8e9  gate_CaseI103Family19Band0PerClause.log
0e545ccc41a6506eea25d459eb5e351c  gate_CaseI104Family17AssemblyObligation.log
9ea2849e73ea318187ab9ce7fa42b962  gate_Round148RankUsedCrossWordThresholds.log
0828fe73c0fb39b01f73ef8775e79a4f  REJECTED_Round147_lane_memcap100.log
d41d8cd98f00b204e9800998ecf8427e  REJECTED_Round147_lead_timeout420s_empty.log
```
Byte-identity is what makes D1 a genuine puzzle: the archived logs **are** the files in `/tmp` that the Lead's own redirects would have produced, and a shell redirect records no user.

**11 — the Σ arithmetic (python heredoc #2, disclosed: sums of integers already printed above)**

```
6-of-6  lines 3345  bytes 175975  thm 281  prints 283  zero 92  dep 191  choice 16
LEAD-2  lines 1369  bytes 77190   thm 158  prints 160  zero 18  dep 142  choice 0
r36-5   lines 1679  bytes 79981   thm 116  prints 117  zero 77  dep 40   choice 2
gate-4  prints 169  zero 6  choice 0
closures: 92+191 = 283 | 77+40 = 117 | 18+8 = 26 | 0+134 = 134
```

**12 — the record's own snapshot, and the archive's growth**

```
$ wc -l research/CAMPAIGN_STATE.md ; md5sum research/CAMPAIGN_STATE.md
7805 research/CAMPAIGN_STATE.md
74be4c36d6f9de6d641e2fb5aca5fd1b  research/CAMPAIGN_STATE.md
$ ls -la --time-style=+%H:%M research/gate-logs-2026-12-10-round37/
5 entries at 18:59  →  8 entries at 19:00  (README.md, gate_CaseI103…log, 2 REJECTED_Round147…logs added)
```

### Numbers in this document that I did **not** verify, listed rather than omitted

1. **`[F9C37LOG]`'s 150 lines / md5 `714c7f60…`, and every `[E]` figure of §2 L8** — the file is absent (command 9). Reported, not measured: `2576`/`176` from F9, `exclusive(k) = 1024/320/176`, `8191/8191`, `FAM19_PARTITION`, `EMPTY_AT_T4/T5`, the two `t = 4` mechanisms, the `n = 5` row.
2. **All durations** — `190 s` (`A310`), `5 s` (`R148`, `CI103`), `1 s` (`BP151`, `CI104`), `2 s` (`A311`), `420 s` / `EXIT=124` / `user 18m30s` (`Round147`'s Lead run). No log in the archive records wall clock; every duration is `[转述]`.
3. **Both selftest results** — `[GATE37]` `152/152` (83/83, 69/69) and `[F9C37]` `59/59` (34/34, 25/25). I ran neither tool.
4. **The `88`-clause mirror diff and the Lead's `/tmp` probes** (`a86 4 = 35`, `pred86 4 4 south = false`, `rUsedUpTo blank 56 = 11`) — `[转述]`; I compiled nothing. The `11`/`12` pair is separately *stated in the module* at `:279`/`:284` and is exercised in the kernel, so the *claim* is kernel even though the *probe* is not mine.
5. **`git status` / the untracked-record claim (D7)** — `[转述]` from `:7733`; I ran no `git` command.
6. **The provenance labels of §0.1/D1** — read from two README files and round 37's prose, which disagree; **no measurement can settle them**, which is the point of D1.
7. **Anything about `n ≠ 8`, `L > 12`, families 16–20, or the corridor** — no artifact exists, so there is nothing to verify and nothing is claimed.

### Verdict on this document's own gates

- **`Σ` printed?** **Yes, four times, each with its domain in the same cell** — `Σ(6 of 6)` metadata and axiom columns (§4.2), `Σ(2 of 6)` `[L]`-only (§4.3), `Σ(5 of 5)` round-36 (§4.5), `Σ(4 of 4)` gate logs (§4.4) — and **refused twice, with the exact string `Σ REFUSED (unmeasured input)`** (§4.6, §5.2), plus one provenance refusal named separately.
- **`—` cells printed:** **10** — `[F9C37LOG]`'s md5/lines/bytes in §0.3 (3), `[R147]`'s `[]`/`choice`/provenance cells in §0.2 (3), the gate table's four `release-pass compile` cells in §5.2 (4, plus the Σ row's `— ×4` marker, which is not a cell) — all of them accounted for in §4.6, none of them silently filled.
- **Unverified numbers:** 7 classes, listed above by name, none omitted.

<!-- footer. A file cannot contain its own digest, so `wc -l` and `wc -c` cover this WHOLE file, the md5 covers it
     MINUS these three comment lines (`head -n -3`), and every field is fixed-width so filling it changes no byte:
     wc -l = 0677   wc -c = 082375   md5sum(head -n -3) = 710a13d886c2498b91eabad605493ade -->
