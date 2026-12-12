# Preprint v11 — Appendix R, delta 11: round 38's ten lanes, the two corrigenda that survived re-measurement, and two that did not

**Lane:** F10, round 39 (paper / release draft). **Owned file:** this one, created. **No other file touched, renamed, edited, compiled or run** — no `.lean` written, no `.olean` read, no `lake build`, no gate tool executed, no census script executed, no `git` write, no tag, no `gh release`, no Zenodo call. `SingleBlackEarly` / `SingleBlackFull` neither opened nor mentioned except in this sentence. **Snapshot:** `2026-12-10 20:16 +08:00`.

**Deliverable, stated before anything else, because it is the point of the lane:** the Lead's round-38 closeout contains **six** corrections of its own prose (§3). I re-measured every one of them from bytes in this pass. **Two hold exactly** (E3, D1). **Two hold in substance and are mis-cited by one line or one numeral** (D2, D6). **One is wrong in the numeral it substitutes** (D5: the correct count is **15** zero-axiom *theorems*, not 16). And **two corrigenda were never propagated to the file they correct** (§3.4 D8, D9), so the round-37 archive still ships both withdrawn claims. The list in §3.4 is the actual deliverable; §2 is its evidence.

**The disk moved while this was written, three times, and every move is part of the evidence.**

1. `research/CAMPAIGN_STATE.md` was first read at **7,882 lines / md5 `6522bba943d472b9ed7c71a5132962ee` / mtime `19:10:47`**, and at the snapshot is **7,940 lines / 1,259,804 B / md5 `f8b5447971e34517cf283078e79a162d` / mtime `20:14:42`**. The +58 lines are round 39's heartbeat appended at `:7883`–`:7940`, an **append**: every citation below `:7882` was taken from bytes that did not change, and every citation at or above `:7886` did not exist when the pass began. Where I quote round 39 I say so.
2. `scratch-codex/persist-c/Round147UnicyclicRankOneWindow.lean` — a module the record marks `REJECTED` — is **not the file the rejection was issued against**. Round 37 gated it at **2,609 lines / 636,455 B / md5 `ca74da31ce4cbcae707c372fbccb7fec`**; at this snapshot it is **5,282 lines / 723,562 B / md5 `77d2c5844999cdce8da9f0382ead1be4` / mtime `19:11`**, i.e. it was rewritten *inside round 38*, after its verdict, against round 38's own adopted rule 2 (`:7800`, "a `REJECTED` file hands the next lane the *cell*, never the bytes"). Its `#print axioms` block grew from **268** to **492** rows. Recorded as **D5** in §3.4; nothing in either version is quoted as a numeral here, and the verdict `REJECTED` is unaffected.
3. `research/gate-logs-2026-12-10-round37/REJECTED_Round147_lane_memcap100.log` **no longer exists under that name** — it was renamed mid-round-38 to `REJECTED_Round147_memcap100.log`, md5 unchanged at `0828fe73c0fb39b01f73ef8775e79a4f`. My predecessor's §SELF-MEASURE command 5 prints the old name. Rename, not content change; but a path in a paper is a citation, and that one no longer resolves.

**Predecessor:** `research/PREPRINT_V11_DELTA_V10.md` — **677 ls, 82,375 B, md5 `98338128b5b4bc29a1a53980e06148ae`**, re-measured this wake. Its footer claims `md5sum(head -n -3) = 710a13d886c2498b91eabad605493ade`; I recomputed that exact command and got **`710a13d886c2498b91eabad605493ade`** — **verified**, second consecutive delta whose footer survives an outside check. Its skeleton, scope tags, `LICENSES`/`DOES-NOT-LICENSE` pairing, `—` rule and Σ refusal are carried forward **in shape**; its §2 (round 37) is settled and is not restated here; its §7 UNVERIFIED list is closed or re-opened item by item in §7 below.

**Verbs used:** `wc`, `stat`, `md5sum`, `grep`, `ls`, `find`, `sed`, `head`, `tail`, `date`, `cmp`, and **one** `python3` heredoc, disclosed: it classified every `#print axioms` *row name* in eleven gate logs against that module's own `def`/`theorem` declarations, printing eleven integers per module. It imported no project module, wrote no byte, and reads only text that a `grep` could also have read — it exists because the round-38 metric defect is precisely a name-vs-kind question that `grep -c` cannot ask.

---

## 0. Reading guide

### 0.1 Scope tags

Unchanged from delta 1 §0.1: `[K]` kernel theorem · `[K0]` kernel, axiom-free · `[KD]` kernel whose content is a finite `decide` · `[O]` open `def … : Prop` · `[E]` external computation, outside the kernel · `[?]` self-reported with no archived log · `[N]` no artifact · `[R]` rejected · `[M]` missing (no file). `def : Prop` is never a theorem.

Carried from round 38 (`:7801`, rule 3, "archive provenance is part of the verdict"): `[L]` the log is a **Lead** compile of the accepted bytes · `[LN]` the **lane's own** compile · and, added by the round-38 D1 correction itself, **`[A]` `AMBIGUOUS`** — the honest label when one path (`/tmp/gate_<Module>.log`, `scripts/gate_one.sh:14`) is written by both the Lead and the lane and no log byte records which. **`[A]` is round 38's only contribution to the apparatus, and it is a tag that admits ignorance rather than a tag that asserts provenance.** A Σ may sum `[L]` rows only; `[A]` rows are printed and excluded.

### 0.2 Citation key — ten lanes, five modules, two absences, three records

Every cell 实测 this wake from module bytes and log bytes unless marked `[转述]`.

| key | lane | module / artifact | md5 | lines | bytes | prints | thm | zero-ax **thm** | `choice` | log | prov |
| :--- | :-: | :--- | :--- | ---: | ---: | -: | -: | -: | -: | :--- | :-: |
| `[R149]` | P1 | `persist-c/Round149RankOneCorridorTenRepair` | `6bfa83d24ef6` | 1,278 | 48,532 | **158** | **158** | **1** | **15** | `round39/gate_Round149.log` | `[L]` |
| `[A312]` | P2 | `persist-a-width/A312CutFreeEightDeficitIdentity` | `34a8e3a54f36` | 216 | 9,348 | 16 | 16 | **11** | 0 | `round38/gate_A312…log` | `[L]` |
| `[A313]` | P3 | *no file* | **—** | **—** | **—** | **—** | **—** | **—** | **—** | **—** | `[M]` |
| `[S114]` | P4 | `persist-b/S114LayerTablePeriodOneExclusion` | `104b020132ac` | 345 | 15,721 | 15 | 15 | **7** | 0 | `round38/lead_gate_S114…log` | `[L]` |
| `[S115]` | P5 | `persist-b/S115CandidateGeomSufficiencyProbe` | `d0cd2865aef7` | 313 | 15,159 | 23 | 23 | **5** | 0 | `round38/lead_gate_S115…log` | `[L]` |
| `[BP152]` | P6 | *no file* | **—** | **—** | **—** | **—** | **—** | **—** | **—** | **—** | `[M]` |
| `[CI105]` | P7 | `persist-d/CaseI105Family18Q8ClauseTable` | `faee13b03ef9` | 1,208 | 47,662 | **120** | **120** | **7** | 0 | `round39/gate_CaseI105.log` | `[L]` |
| `[GATE38]` | F8 | `scripts/gate_round38.py` + `research/GATE_TOOL_ROUND38.md` | `faec9b9c67b4` / `e99d20cd6921` | 2,295 / 598 | 111,919 / 38,290 | **—** | **—** | **—** | **—** | not run by me | — |
| `[F9C38]` | F9 | `scripts/fam_census_round38.py` + `research/F9_ROUND38.md` | `4fb777416a43` / `a7a2d07e1b96` | 1,418 / 652 | 59,569 / 36,869 | **—** | **—** | **—** | **—** | **LOG ABSENT** | `[E]` |
| `[D10]` | F10 | `research/PREPRINT_V11_DELTA_V10.md` | `98338128b5b4` | 677 | 82,375 | **—** | **—** | **—** | **—** | footer **verified** | paper |
| **Σ(5 of 10)** | — | the five accepted Lean lanes | — | **3,360** | **136,422** | **332** | **332** | **31** | **15** | 5 of 5 | all `[L]` |

Arithmetic, checked: `1278+216+345+313+1208 = 3,360`; `48,532+9,348+15,721+15,159+47,662 = 136,422`; `158+16+15+23+120 = 332`; `1+11+7+5+7 = 31`; `15+0+0+0+0 = 15`; and the row-wise closure **`31 + 301 = 332`**, where `301 = 157+5+8+18+113` is the taxed-row total measured per log. The domain is printed in the cell because the round has **ten** lanes and only **five** of them are `.lean` rows with an axiom block; the other five are **two absences and three records**, and no column of theirs is a theorem count.

**Three facts this table makes visible that no row states on its own.**

1. **`[R149]` carries `Classical.choice` rows, and no earlier Front-C module did** — **15** of them, all `[propext, Classical.choice, Quot.sound]`: the same `Int`-`omega` mechanism as `[BP151]`'s 12 and `[CI104]`'s 4. The comparison is measured only against the other Front-C row with a Lead log, `Round146`, whose 13 rows are `0` `choice`; `Round147`, the third, has no audit rows at all. So the sentence "Front C is choice-free" is false as of this round, and the stronger "no Front-C module ever carried choice" is unsupported rather than refuted — the module that would have settled it is `REJECTED`. Round 37's ledger said "16 `choice` rows (BP151 12, CaseI104 4)" (`:7767`); round 38's two gated Lean lanes add **15**, so the campaign's `choice` total over the seven Front-C/B′/D modules accepted in rounds 37–38 is **31**, and no round-38 sentence says so.
2. **`[CI105]`'s 120 rows are 54 clauses at `t = 4` plus 54 at `t = 5` plus 12 others.** Measured: `grep -cE '^theorem ci105_clause.*_t4'` = **54**, `…_t5` = **54**, so `54+54+12 = 120`. The clause count itself is a `decide`, `caseI105_clause_count_eq : caseI105_clause_count = 54` (`:535`), and it is **axiom-free** — one of the 7.
3. **`[A312]` is the only module in the five whose 16 prints are 16 *theorems* with 11 axiom-free** — a ratio of `11/16` that is the round's highest, against `[CI105]`'s `7/120` and `[R149]`'s `1/158`. That is a property of what the lanes were asked to do (numerals vs symbolic traces), not a quality ranking, and it is exactly the kind of column a summary sentence flattens into "axiom-free rows" — the metric defect of §3 D5.

### 0.3 The census run, and the second consecutive round in which it has no bytes

`research/F9_ROUND38.md:513`–`:516` records the round-38 census as **208 lines, md5 `3aea5907d8a648f752c1e357c3381dec`, "both runs", `cmp` clean**, and `:519`–`:520` records `--selftest` as **4 lines, md5 `a67522a2f3fbbebd751236a232ce2ca1`**. Both digests appear in exactly one file on this disk — the note that reports them:

```
$ grep -rl '3aea5907d8a648f752c1e357c3381dec' .          → research/F9_ROUND38.md   (only)
$ find . /tmp -name '*.log' -newermt '2026-12-10 18:40' | xargs md5sum | grep -E '3aea5907|a67522a2'
(no match)
$ find . /tmp -name '*census_round38*'
./scripts/__pycache__/fam_census_round38.cpython-314.pyc
./scripts/fam_census_round38.py
```

The **script**'s bytes are verifiable and I verified them: `fam_census_round38.py` is 1,418 lines / 59,569 B / md5 **`4fb777416a437ed9ab280b8230db76ac`**, exactly the three values `F9_ROUND38.md:527` claims. The **run output** is a `[?]`. This is the **second consecutive round** in which the F9 lane's evidence is cited and not archived (round 37's `714c7f60…` is still absent; §3 D2), and it is now a pattern rather than an incident: the campaign archives what it *gates* (compile logs — 5 of them this round, byte-copied) and does not archive what it *cites* (census output). One line in a brief would fix it; I flag it as **D7**.

---

## 1. What round 38 is

### 1.1 The shape, in one paragraph

Round 38 was dispatched to **open seven new fronts and settle one metric** (`:7780`–`:7794`): Front A below `L = 13`, Front B′ second moment, the Front-C corridor at `N = 10` — the cell round 37 left empty — Front B's period-1 and sufficiency rows, and Front D's fifth-round family-18 debt. It came back **5 of 7 Lean lanes accepted, 2 absent**, plus three non-Lean lanes with no verdict at all. The strongest result is `[R149]`: **the rank-1 corridor's `N = 10` cell is empty for every state**, `r149_N10_cell_empty (s : State) : rUsedUpTo s 10 ≤ 1 → revisitCount s 10 ≤ 1` (`:1036`), by **128 chunked `decide` theorems** — `chunk k : List (List Bool) := (allLists 10).drop (k*8) |>.take 8` (`:148`), decomposed by `allLists10_decomp : allLists 10 = (List.range 128).flatMap chunk` (`:486`) — at **8 words per `decide`**, which is the number the memory-cap product rule demands and the number `Round147` did not use. Around it: `[A312]` **closed** `A311`'s bare deficit `Prop` by instantiation; `[S115]` **refuted** the sufficiency hope with the all-white word; `[S114]` derived `minimalPeriodP = 4` from four residue tests rather than baking it into a `match`; and `[CI105]` booked family 18's 54 clauses **twice**, at `t = 4` and at `t = 5`. Against that: **`A313` and `BP152` produced no file at all** — not rejected, **absent** (`find . -name 'A313*' -o -name 'BP152*'` → empty) — so Front A's `L = 13` prediction `5152` and Front B′'s second moment are both still outside the kernel, and the Lead's own conflict rule (`:7805`, "if `A313`'s `L = 13` kernel count disagrees with F9's prediction, the kernel wins") **never fired because there was nothing to compare**.

### 1.2 The tally, and the same label-outruns-rows error in a new place

`research/CAMPAIGN_STATE.md:7882` reads: "**Round-38 tally: 3/10 gated (P2 `A312`, P4 `S114`, P5 `S115` — all `PASS`).** Seven lanes running (`Round149`, `A313`, `BP152`, `CaseI105`, **F8, F9, F10 settled**), not polled."

The parenthesis **labels three of its seven names as settled**. So the number of lanes *running* at that sentence is **four**, not seven, and the sentence is the round-37 E4 genus one round later: **a count whose label covers more rows than the rows it counts**. It is a smaller error than E4 (which said "eight" for six) because the parenthetical is self-correcting — a reader who reads to the end of the clause gets the right set — but it is the same species, and it recurs in the sentence that closes the round in which E4 was corrected.

The **round-39** closeout sentence has the mirror defect. `:7940` reads: "**Round-39 tally at close: 2/10 gated** (both carried from round 38 — `Round149`, `CaseI105`, both `PASS`)". The `2` and the `10` belong to **different populations**: round 39 dispatched ten *new* lanes (`:7919`–`:7934`) of which **zero** landed, and the two gated rows are two of **round 38's** lanes. A reader who takes `2/10` as round 39's own rate gets the exact inverse of the fact that `:7940` states in its own next clause ("zero round-39 lanes landed inside the window"). The correct pair of statements is: **round 38 dispatched ten, closed at 3/10 gated, and finished at 5/10 after round 39 gated its two carried lanes**; **round 39 has gated 0 of its own ten.**

| outcome (round 38's dispatch) | lanes | count |
| :--- | :--- | -: |
| `PASS`, `.lean` module | P1 `[R149]`, P2 `[A312]`, P4 `[S114]`, P5 `[S115]`, P7 `[CI105]` | **5** |
| **no file** (`[M]`) | P3 `A313`, P6 `BP152` | **2** |
| no verdict issued | F8 `[GATE38]`, F9 `[F9C38]`, F10 `[D10]` | **3** |
| `REJECTED` | — | **0** |
| **total** | — | **10** |

**`5 + 2 + 3 + 0 = 10`.** Round 38 is the first round in three with **no rejection**; it is also the first with **no verdict at all on all three non-Lean lanes**, which is a different silence: the Lead reviewed `[D10]`'s errata particle by particle (`:7835`–`:7842`) and issued no lane verdict, and `[GATE38]`/`[F9C38]` are mentioned in round 38's prose **only** in the dispatch table. I do not issue verdicts (§Hard constraints); every one of those three rows is marked **UNVERIFIED** in §2 and §7.

### 1.3 The two absences, stated once and applied everywhere below

> **`A313` is `[M]`** — no `.lean`, no log, no numeral. `find . -name 'A313*'` returns empty; `:7888` says it "did not land and is counted nowhere"; `:7827` had already handed it the *general* claim "`n = 5` and `n = 8` tables coincide for all `L ≤ 11`". That obligation is now **unowned**, and round 39 re-issued the `L = 13` work under a new filename (`A314`) rather than reuse the name.
> **`BP152` is `[M]`** — same measurements, same emptiness. Front B′'s second moment does not exist.

Both are excluded from **every** Σ in §4 as **non-rows**, not as rows with `—` cells: a missing file has no invalid axiom column, it has no column. These are **absences, not rejections** — the campaign's third distinct outcome class, and one the record had not previously had to tabulate, because in rounds 36–37 the missing lane was re-dispatched and then rejected.

---

## 2. The round-38 delta: ten rows, each with its quartet

### L1 `[R149]` — the corridor cell at `N = 10` is empty for **every state** (1,278 ls · `6bfa83d24ef6` · `[L]` 1350 s `[转述]`)

**PROVED (kernel, `[KD]` at the leaves).** `r149_N10_cell_empty (s : State) : rUsedUpTo s 10 ≤ 1 → revisitCount s 10 ≤ 1` (`:1036`), and the four-conjunct `r149_rank_one_corridor_ten_master` (`:1101`) whose fourth conjunct is the **inhabitation**: `∃ s : State, rUsedUpTo s 10 = 1 ∧ revisitCount s 10 = 1`, discharged by `tb_N10_rank_one_witness` (`:1095`), a `decide` that is the file's **only** axiom-free row. The bridge is `rofL10_eq_rUsedUpTo` + `revofL10_eq_revisitCount` + `realizable_of_state`, so the statement is about `State`, not about a list. The exhaustive part is **128 theorems `ch0_ok … ch127_ok`**, each `chunk k` holding **8** sequences of `allLists 10` (1,024 total), decomposed by `allLists10_decomp` over `List.range 128`.

**LICENSES** — the rank-1 corridor's `N = 10` cell is **empty**, universally over `State`, by the same route that settled `N = 9`; the envelope `r149_N10_envelope` and the sharpening `r149_counterexample_not_ten` (if the corridor is inhabited at all, it is not at `N = 10`). Second, it licenses a **method**: 128 `decide` leaves of 8 words each cost **1,350 s** (`[转述]`, `round39/README.md`) and fit the cap, which is the first measured point on the campaign's own `(words) × (steps × work)` product curve at the *small* end — `A310` 64 × short = 190 s, `Round147` 32 × 10 steps = OOM, `[R149]` 8 × 10 steps = 1,350 s. Third, and stated because nobody else has: it is the **first Front-C module with `choice` in it** (15 rows), so "Front C is choice-free" is now a false sentence about the campaign.

**DOES NOT LICENSE** — **nothing at `N = 11` or above.** The header's `CEILING` says so and says why: `Round139`'s `N = 9` module "has no `.olean` in the tree", so the `11 ≤ N` reading is *not* assembled here — `r149_counterexample_not_ten` plus a gated `Round139` would give it, and the second half is missing. Also not licensed: the global `∀ N` corridor (`r149_unicyclic_revisit_le_one_open`, `:1087`, bare, never asserted); the 152 non-realizable counterexample sequences (they are the probe's, `[?]`); and the header's probe table `688 / 386 / 152 / 0`, which lives in `/tmp/r149/probe.py` with no archived run — see §3.4 D10 for what that costs.

**AXIOM PROFILE** — `[]` **1** · `[propext]` **134** · `[propext, Quot.sound]` **8** · `[propext, Classical.choice, Quot.sound]` **15** · `sorryAx` **0** · 158 rows, `134+8+15+1 = 158`. 实测 from `gate_Round149.log` (158 lines, 158 audit rows, no preamble, no memory-cap marker).

### L2 `[A312]` — `A311`'s bare deficit `Prop` is closed, and the 176 is now a `Nat` equality (216 ls · `34a8e3a54f36` · `[L]` 2 s `[转述]`)

**PROVED (kernel).** `a312_deficit_eq_176 : 2 * (a296_cutFreeList 8 11).length - (a296_cutFreeList 8 12).length = 176` (`:63`) — two rewrites from `A310`'s own numerals, **no re-census**. Then `a312_a311_deficit_count_identity : a311_deficit_count_identity` (`:73`), which `unfold`s `A311`'s definition and rewrites `a311_count_5_12` (2752) and `a310_cutFree8_L12` (2576). And the mechanism on one word: `a312_cut_word_L12_not_cutFree` (`:144`) / `a312_cut_word_L12_not_mem` (`:154`).

**LICENSES** — `A311:310`'s bare `def : Prop` is **a theorem**, and it is closed **whole**, not instantiated: the `Prop` is closed (no `∀`), which is the one shape in which "proving one case" and "proving the obligation" coincide. That is the check that makes this lane legitimate rather than circular, and the round-38 record made it explicitly (`:7811`). Second, the two deficit readings coincide because `2·1376 = 2752` — arithmetic, not a coincidence of the census.

**DOES NOT LICENSE** — **`A311`'s *other* bare `Prop`.** `A311` contains **4** declarations of the form `def … : Prop` (measured: `:65` `a311_matchAt`, `:310` `a311_deficit_count_identity`, `:316` `a311_cutByOnly6`, `:348` `a311_deficit_mechanism_open`), of which **two are bare** (`:310`, `:348`). `A312` closes the first; `grep -c 'a311_deficit_mechanism_open' A312…lean` = **0**, so the mechanism obligation is **untouched and unmentioned**. Round 38's heading (`:7807`) says "A311's bare `def : Prop` is **closed**", singular and definite, over a file with two; and the round-37 delta said the same file's `176` was unlicensed — that half is now discharged, the other half is not. Also not licensed: any `n ≠ 8`, any `L ≥ 13`, any per-`k` exclusion count, any rate.

**AXIOM PROFILE** — `[]` **11** · `[propext]` **1** · `[propext, Quot.sound]` **4** · `choice` **0** · `sorryAx` **0** · 16 rows, `11+1+4 = 16`. 实测 from `gate_A312…log` (16 lines). Zero `def` rows printed: the file's one `def : Prop` (`a312_honesty_boundary`, `:170`) is **not** in the axiom block, and `a312_honesty_boundary_holds` is the theorem that proves it.

### L3 `[A313]` — **absent**: `[M]`, and the `L = 13` prediction is unarbitrated (no file)

**WHAT WAS DISPATCHED** (`:7788`): "`n = 8, L = 13` with **64-word chunks** (calibrate on `L = 12` ⇒ `2576` first), and the `k = 6` threshold confined to `L ∈ {11, 12}`". **WHAT EXISTS:** nothing. `find . -name 'A313*'` → empty; `F9_ROUND38.md:53` predicts `|cutFree 8 13| = 5152`; no kernel statement about `L = 13` exists in the repository.

**LICENSES** — **nothing.** An absent file is not evidence that `n = 8, L = 13` is hard, and it is not evidence that `5152` is wrong.

**DOES NOT LICENSE** — the prediction, the general coincidence "`n = 5` and `n = 8` tables agree for all `L ≤ 11`" (`:7827`), and any statement about the width-6 threshold's confinement, which was the lane's second deliverable. Round 39 re-issued the work as `A314` (`:7923`), and I record the rename because a reader chasing the brief's filename will not find it.

### L4 `[S114]` — period 1 excluded in **both** directions, and `4` derived rather than baked (345 ls · `104b020132ac` · `[L]` 1 s `[转述]`)

**PROVED (kernel).** `s114_period_one_excluded_P : ∃ N, dirOf (N+1) ≠ dirOf N` with witness `N = 0`, its `c`-direction twin, `s114_period_three_excluded`, and the pair `s114_minimal_period_pair : minimalPeriodP = 4 ∧ minimalPeriodC = 2`. The load-bearing structure is that `minimalPeriodP` is a **computable search** over `1,2,3,4` and `s114_minimalPeriodP_eq_four` unfolds it and rewrites the four residue-test values **from theorems**, so `4` is not a constant smuggled into a `match`.

**LICENSES** — round 31's two named-but-never-closed rows are rows: period 1 is excluded in `P` and in `c`, both minimal periods are pinned, and the `c`-test's definition as `s114_periodP (2*n)` is the right translation because a `c`-shift of `n` adds `2n` to `P + 2c`. The derivation shape — a `def` whose value is *forced* by proved residue tests rather than *asserted* — is the one the campaign should copy for every future minimal-period claim.

**DOES NOT LICENSE** — anything about the layer table beyond the two minimal periods; the two `def … : Prop` in the file (`s114_isPeriodP`, `s114_isPeriodC`) are **predicates**, not obligations, and neither is printed in the axiom block, so neither inflates the 7. Also not licensed: any claim that the `S103`/`S106`/`S108` necessity chain is a criterion — that is `[S115]`'s question, and it is answered negatively.

**AXIOM PROFILE** — `[]` **7** · `[propext, Quot.sound]` **8** · `choice` **0** · `sorryAx` **0** · 15 rows, `7+8 = 15`. 实测 from `lead_gate_S114…log` (15 lines, no preamble).

### L5 `[S115]` — parity is necessary and **not** sufficient, and the counter-witness is the all-white word (313 ls · `d0cd2865aef7` · `[L]` 1 s `[转述]`)

**PROVED (kernel).** `s115_sufficiency_false` — at `P = 24` (residue 0) with `w = 0` the popcount parity condition holds and `candidateGeom 24 0 = false` — and `s115_residue0_even_not_sufficient`, which kills the **stronger** form `P % 4 = 0 ∧ popcount even ⇒ candidateGeom` with the same witness. Four positive points are kernel-checked as inhabitation, and the five zero-axiom rows are the five `s115_eval_*_mod4` arithmetic leaves.

**LICENSES** — a **negative with a witness**: the sufficiency direction of `s106_open`'s question is false, so `S103`/`S106`/`S108` stay necessity theorems and no future lane may quote them as a criterion. It also licenses a *pedagogical* correction worth recording in a release body: the Lead's own brief (`:7791`, as written at `:7786` ff.) proposed the all-white word as a **positive** structured family, and the lane found it to be the **counterexample**. The brief was wrong and the lane did not follow it; that is the behaviour a brief should reward, and it is the only place in round 38 where a lane refuted its own instruction.

**DOES NOT LICENSE** — sufficiency in any direction, at any `P`; the residues `P % 4 = 1, 3` (untouched, and round 39's P4 owns them); the realizable family. And the refutation only bites **because the predicate is the real one** — `grep -cE '^\s*def\s+(candidateGeom|countTrue)'` on the file is 0 and it resolves `S87.candidateGeom` transitively; had it redefined the predicate, `s115_sufficiency_false` would be a statement about a local copy and worth nothing.

**AXIOM PROFILE** — `[]` **5** · `[propext]` **18** · `choice` **0** · `sorryAx` **0** · 23 rows, `5+18 = 23`. 实测 from `lead_gate_S115…log`. Two `def … : Prop` (`s115_mask1_residue2_family` `:261`, `s115_open_parity_sufficient_ge_bound` `:271`), neither printed.

### L6 `[BP152]` — **absent**: `[M]`, and B′ stays retired *and* unenlarged (no file)

**WHAT WAS DISPATCHED** (`:7791`): "exact second moment / spread, probe-first, and one natural conjecture confirmed or refuted; B′ stays **retired**". **WHAT EXISTS:** nothing. `find . -name 'BP152*'` → empty. Round 39 re-issued it as `BP153` (`:7924`).

**LICENSES** — **nothing.**

**DOES NOT LICENSE** — a second moment, a spread, or any sharpening of `[BP151]`'s fiber cardinalities. The consequence for §6 is direct: round 37 could say B′ is "enumerated, not merely retired" on the strength of `[BP151]`; round 38 adds nothing, so that sentence is neither weaker nor stronger than it was, and a release body may not imply progress.

### L7 `[CI105]` — family 18's 54 clauses, booked at **both** `t = 4` and `t = 5`, with the ceiling written three times (1,208 ls · `faee13b03ef9` · `[L]` 6 s `[转述]`)

**PROVED (kernel).** The partition **as counts, by `decide`**: `ci105_band0_count_eq : ci105_band0_count = 18` (`:533`), `ci105_band1_count_eq = 36` (`:534`), `caseI105_clause_count_eq : caseI105_clause_count = 54` (`:535`) — all three **axiom-free**. Then **54** per-clause theorems at `t = 4` and **54** at `t = 5` (measured by name: `grep -cE '^theorem ci105_clause.*_t4'` = 54, `_t5` = 54), the band-0 conjunction `ci105_band0_all_hold_4`, and the array-length witness `ci105_band0_t5_witness_array_length = 18` (`:1040`), also axiom-free.

**LICENSES** — the five-round family-18 debt is a **table with per-clause rows at two `t` values**, and the count `54 = 18 + 36` is a `decide` over list lengths rather than a subtraction. The honest-ceiling pattern is now the campaign's house style and `[CI105]` writes it three times (`:47`, `:69`, `:83`): the count is a count of **declared clauses**, not a claim that the clause set is complete.

**DOES NOT LICENSE** — completeness of the table; family 18 proved; band-1 assembly; `m95_even` cleared. The three obligations `ci105_step_open_obligation` (`:1052`), `ci105_no_drift_open_obligation` (`:1063`), `ci105_q8_full_linear_excess_open_obligation` (`:1074`) are bare `def : Prop`, **never asserted and never printed** — measured: they occur only at their definitions plus the header list at `:58`–`:60`, and no `theorem` mentions them. `m95_even` appears **3** times in the file and always as `m105_even`, a **verbatim local mirror** of `CaseI95.m95_even`; a mirror is not a discharge, and the round-38/39 prose correctly says "never cleared". Note also that the file measures **4** declarations of form `def … : Prop`, of which **3 are bare** — the fourth is `ci105Band0Holds (t : Int) : Prop` (`:986`), a parameterised predicate. The record's "three bare `def : Prop`" is right; a `grep -c '… : *Prop'` on this file returns 4 and would be wrong to quote as "four obligations".

**AXIOM PROFILE** — `[]` **7** · `[propext]` **1** · `[propext, Quot.sound]` **112** · `choice` **0** · `sorryAx` **0** · 120 rows, `7+1+112 = 120`. 实测 from `gate_CaseI105.log`; **zero `def` rows printed**, so the `7` are 7 theorems, not 7 printed lines of mixed kind — the D5 defect does not recur here, and this is the first module since round 37 for which that sentence is checkable and true.

### L8 `[GATE38]` — the memory-cap verdict gets its own name, and no verdict was issued on the lane (2,295 ls · `faec9b9c67b4` · **not run by me**)

**WHAT IT CLAIMS (tool, `[转述]` — this lane runs no tool).** `research/GATE_TOOL_ROUND38.md` records: a new severity level **`REJECTED_BY_MEMORY`**, demonstrated *positively* on round 37's real log (`MODULE_VERDICT REJECTED_Round147_memcap100 = REJECTED_BY_MEMORY`, `:80`) rather than on a synthetic one; a **`SIGMA_MEMORY_RULE_DEMO`** that force-includes the memcap record and shows the Σ **does not move** (`:101`, "excluded_memory=1 … the Σ of the measured cells is unchanged: 160"); `SIGMA_INPUT_UNMEASURED` for `—` cells; and a `SELFTEST_PASS=45/45` whose denominator is the control count with the round-30 `numerator_is_not_denominator` shape printed as a *prevented* output (`:385`, `:420`–`:429`).

**What I could verify from bytes without running it:** the script is **2,295 lines / 111,919 B / md5 `faec9b9c67b4fbf1a9b5237747a5aa53`**, exactly the three values `GATE_TOOL_ROUND38.md:11` prints; `REJECTED_BY_MEMORY` occurs **19** times and `SIGMA_INPUT_UNMEASURED` **3** times in the script; the `DEF_PROP` axis is present in the script (`scan["def_prop"]`, `DEF_PROP_STATED`, `:591`–`:609`), so the metric that §3 D5 is about **has a tool-side implementation as of round 38**. What I did **not** verify: any selftest result, any aggregate, and the claim that the tool cannot start a compiler.

**LICENSES** — a verdict axis that distinguishes *the kernel refusing to check* from *a module that failed*, and a Σ rule that is **executable**: a memory-cap record cannot enter a sum even when forcibly included. That is the first time in this campaign that a Σ rule has been demonstrated by the tool rather than asserted in prose.

**DOES NOT LICENSE** — any mathematics; and **not a lane verdict**, because none was issued. `[GATE38]` is UNVERIFIED in this document.

### L9 `[F9C38]` — the corridor cross-check **agrees** with `[R149]`, and the run's bytes are gone (1,418 + 652 ls · `4fb77741…` / `a7a2d07e…` · `[E]`)

**WHAT IT CLAIMS (`[转述]`, and the digests are not on disk — §0.3).** Two code-disjoint `n = 8` routes plus a closed-form arbiter give `|cutFree 8 L| = 1,2,4,8,12,24,48,96,172,344,688,1376,2576` for `L = 0..12` with `5152, 10304` as **predictions** for `13, 14`; the Front-C corridor is `0` at `N = 10, 11, 12`; and family 18's band-1 prefix table is re-derived.

**The one thing I can check against kernel bytes, and it agrees.** `F9_ROUND38.md:303` gives, at `N = 10`: `pairs 4096`, `realizable 1792`, `rofL ≤ 1` **1544**, `rofL = 1` 664, `corridor 0`. `[R149]`'s header gives: `rofL ≤ 1` (fixed `d`, **all** sequences) **688**, `realizable ∧ rofL ≤ 1` **386**, `rofL ≤ 1 ∧ 2 ≤ revofL` 152, `realizable ∧ …` **0**. The two are reconcilable **exactly**: `4 × 386 = 1,544`, and `4 × 448 = 1,792`. So the two lanes, sharing no code, agree on both numbers that are defined the same way, and they disagree only in **label**: F9's `rofL ≤ 1` column is the *realizable-filtered* count and `[R149]`'s 688 is the *unfiltered* one. A reader comparing the two side by side without that note would report a contradiction of 1,208 words. It is not one; it is two different denominators, and neither document says which denominator its column uses in the same sentence as the number.

**LICENSES** — `1,544 = 4 × 386` and `corridor = 0` at `N = 10` are now supported by **two independent computations and one kernel module**; the diagnostic value of a code-disjoint route is demonstrated on a number that had no kernel answer before `[R149]`; and the honesty of the `PREDICTION` label on `5152` is intact (`:479`: "`L = 13` (`5152`) and `L = 14` (`10304`) are PREDICTIONS, not theorems").

**DOES NOT LICENSE** — theorem status for anything; **its own run bytes** (§0.3, D7); `L = 13`/`L = 14`; anything above `t = 200`; and — the sentence I would put in front of a co-author — it does **not** license "the corridor is empty at `N = 10, 11, 12`" as a kernel statement, because only `N = 10` is `[R149]`'s; `N = 11, 12` are this lane's arithmetic.

### L10 `[D10]` — the predecessor: a verifiable footer, and one path it invented (677 ls · `98338128b5b4`)

**PROVED (paper, self-consistency only).** Round 37's ten rows with pairs, four `LEAD_ERRATA`, three record defects (D1–D7), the `Σ` refusal machinery, and a `v0.3.1` body draft with `—` in the column it does not own.

**LICENSES** — round-37 facts only, plus one structural thing worth keeping: **its footer is checkable from outside** (`md5sum(head -n -3)` reproduces `710a13d886c2498b91eabad605493ade`; `wc -l 677`, `wc -c 82,375` both hold at this snapshot), and the Lead re-verified the same field independently at `:7833`. Two independent checks of one footer is the strongest provenance statement in this campaign's paper trail.

**DOES NOT LICENSE** — any round-38 fact, and **one of its own paths**. `[D10]`'s §0.3 prints the census log under the name `fam_census_round37.all.log`. **No site in the repository cites that filename** — `F9_ROUND37.md:459` prints a digest and a line count with no name, and `CAMPAIGN_STATE:7504` prints the digest and calls it "the lane's archived digest". The file is absent (`find` → no match on the digest), and so is the *name*: the round-37 delta supplied a plausible one. That is my lane's own defect, one delta back, and §3.4 D11 records it rather than letting the current delta inherit it.

**METRIC PROFILE** — `—`. No axiom block exists in a paper lane; the only numbers it may contribute to a Σ are the ones it measured, and those are in its own §4.

### 2.1 The ten pairs, in one table

| lane | LICENSES (cite) | DOES NOT LICENSE (cite) |
| :--- | :--- | :--- |
| `[R149]` | corridor `N = 10` empty `∀ s : State` (`:1036`); inhabitation (`:1095`); 128 × 8-word `decide` (`:148`, `:486`) | `N ≥ 11`; the global `∀ N` (`:1087`, bare); the 152 non-realizable words (probe, `[?]`); "Front C is choice-free" (it has 15) |
| `[A312]` | `a312_deficit_eq_176` (`:63`); `a311_deficit_count_identity` **closed** (`:73`) | `a311_deficit_mechanism_open` (`A311:348`, untouched); `n ≠ 8`; `L ≥ 13`; any per-`k` count |
| `[A313]` | **nothing** | everything, including the general `L ≤ 11` coincidence (`:7827`) and `5152` |
| `[S114]` | period 1 excluded both directions; `minimalPeriodP = 4` **derived**; `minimalPeriodC = 2` | the layer table beyond these rows; a criterion claim via `S103/S106/S108` |
| `[S115]` | `s115_sufficiency_false` with `(24, 0)`; the stronger residue-0 form refuted | sufficiency anywhere; residues 1, 3; the realizable family |
| `[BP152]` | **nothing** | a second moment, a spread, any sharpening of `[BP151]` |
| `[CI105]` | 54 clauses at `t = 4` **and** `t = 5`; `18/36/54` by `decide`, axiom-free (`:533`–`:535`) | completeness; family 18; the three bare obligations (`:1052`, `:1063`, `:1074`); `m95_even` (mirrored as `m105_even`, not cleared) |
| `[GATE38]` | `REJECTED_BY_MEMORY`; an executable Σ-exclusion rule (`:80`, `:101`); `DEF_PROP` axis in the script | any math; a lane verdict (**none issued**) |
| `[F9C38]` | `1544 = 4×386` and `corridor = 0` at `N = 10` against a kernel module; `5152/10304` labelled `PREDICTION` | theorem status; its own run bytes (**absent**); `N = 11, 12` as kernel; `L = 13, 14` |
| `[D10]` | round-37 facts; a **twice-verified** footer; the Σ-refusal machinery | any round-38 fact; its invented census-log **filename** (§3.4 D11) |

### 2.2 Verbatim signatures

```
[R149]  theorem r149_N10_cell_empty (s : State) :
            rUsedUpTo s 10 ≤ 1 → revisitCount s 10 ≤ 1                              -- :1036
        theorem tb_N10_rank_one_witness :
            rUsedUpTo tbBoard 10 = 1 ∧ revisitCount tbBoard 10 = 1                  -- :1095  (0 axioms)
        theorem r149_rank_one_corridor_ten_master :
            (∀ s, rUsedUpTo s 10 ≤ 1 → revisitCount s 10 ≤ 1) ∧
            (∀ s u v, rUsedUpTo s 10 ≤ 1 → undMult s 10 u v ≤ 2) ∧
            (∀ s N u v, ¬ undMult s N u v ≤ 2 → rUsedUpTo s N ≤ 1 → N ≠ 10) ∧
            (∃ s, rUsedUpTo s 10 = 1 ∧ revisitCount s 10 = 1)                       -- :1101
        def  r149_unicyclic_revisit_le_one_open : Prop := …                          -- :1087 (BARE)
        def  chunk (k : Nat) : List (List Bool) := (allLists 10).drop (k*8) |>.take 8 -- :148  (8 words)
[A312]  theorem a312_deficit_eq_176 :
            2 * (a296_cutFreeList 8 11).length - (a296_cutFreeList 8 12).length = 176 -- :63
        theorem a312_a311_deficit_count_identity : a311_deficit_count_identity := …   -- :73 (closes A311:310)
        def  a312_honesty_boundary : Prop := …                                        -- :170 (BARE, proved)
[S114]  theorem s114_minimalPeriodP_eq_four : minimalPeriodP = 4                       -- (derived, not baked)
        theorem s114_minimal_period_pair : minimalPeriodP = 4 ∧ minimalPeriodC = 2
[S115]  theorem s115_sufficiency_false : …                                            -- witness (P, w) = (24, 0)
        theorem s115_residue0_even_not_sufficient : ¬ (P % 4 = 0 ∧ even → candidateGeom)
[CI105] theorem ci105_band0_count_eq      : ci105_band0_count = 18                    -- :533 (0 axioms)
        theorem ci105_band1_count_eq      : ci105_band1_count = 36                    -- :534 (0 axioms)
        theorem caseI105_clause_count_eq  : caseI105_clause_count = 54                -- :535 (0 axioms)
        def  ci105_step_open_obligation : Prop := …                                   -- :1052 (BARE)
        def  ci105_no_drift_open_obligation : Prop := …                               -- :1063 (BARE)
        def  ci105_q8_full_linear_excess_open_obligation : Prop := …                  -- :1074 (BARE)
```

---

## 3. The corrigenda, carried as corrections of the Lead's own prose

Round 38's corrigenda subsection (`:7831`–`:7863`) issues six corrections to the Lead's own round-38 closeout. **A paper lane's job is not to re-verdict them but to re-measure them**, because a release body inherits whichever version is in the record. I re-measured all six. Two survive exactly, two survive with a citation error, two do not survive.

### E3 — **the withdrawal is correct, and it is the campaign's cleanest self-correction** (verified)

**What round 38 wrote** (`:7764`): "`BP151` carries 12 `Classical.choice` rows … and **round 37's record does not mention it**", repeated as a tagging precondition at `:7776` ("**`BP151`'s 12 `choice` rows were unreported for a whole round.**").

**What the round-37 record says** — I read both lines in this pass:
- `:7597`: "### Round-37 sixth acceptance — P4 `BP151` (**23/23, 2 axiom-free, 12 `choice`**)".
- `:7599`: "**`Classical.choice` = 12**, the highest on any B′-adjacent module this campaign has accepted, and every one of the twelve traces to the `Int`-`omega` iff lemmas … — counted and reported, not smoothed over."

**Disposition.** `:7844` withdraws it in bold: "**Round-38 E3 is withdrawn. `BP151`'s choice count was reported on time and by name, one round before I "found" it.**" **That withdrawal is right, and both cited line numbers are right** — the heading is on `:7597` and the bold count is on `:7599`, exactly as the corrigendum says. The diagnosis is also right and is worth a release body's attention: the defect was **a summary field that did not include a column the row carried** (`:7727`'s one-line ledger names `sorryAx`, `ofReduceBool`, `trustCompiler`, `axiom`, `private theorem`, `native_decide` — and not `choice`), not a lane that hid a number. This is the only one of the six that is **exactly right in substance, in citation, and in diagnosis**.

### E4 — **"eight" becomes "six", verified, and round 38 repeats the genus at `:7882`** (verified, and extended)

`:7767`: "Across **the eight Lean lanes accepted**: … **16 `Classical.choice` rows**". Round 37 dispatched 7 Lean lanes, accepted 6. `:7838` corrects it. **Verified against the round-37 table at `:7747`–`:7758`**: six `.lean` rows (`A310`, `A311`, `BP151`, `CaseI103`, `CI104` as `CaseI104`, `Round148`), three tool/paper rows, one `REJECTED`. **`6 + 3 + 1 = 10`.** The `16 = 12 + 4` was separately correct, which is why the error was invisible: the number was right and the noun was wrong. Round 38 then repeats the shape two lines' worth of distance away — §1.2 (`:7882`, "Seven lanes running" over 4 running + 3 settled; `:7940`, "2/10" across two populations).

### D1 — **`AMBIGUOUS` is the right label, and the reason is one line of a shell script** (verified)

**What round 38 wrote** (`:7776`, first bullet): "**Two of the eight "accepted" rows have no Lead compile of their accepted bytes** — `A311`, `BP151`, `CaseI103`, `CaseI104` are lane logs", and it made that a release blocker.

**What is true.** `scripts/gate_one.sh:14` is `OUT="/tmp/gate_$(basename "$FILE" .lean).log"`. **One path, written by whoever runs it**, and a `#print axioms` dump records no user, no compiler invocation, no md5 of the executable. Meanwhile `:7599` says of *all six* modules "**Gated by me on the bytes:** my own compile in 1 s" — so the prose and the README table disagreed and **no byte could adjudicate**. `:7839` withdraws the blocker as unsupported and substitutes `AMBIGUOUS`.

**Disposition: the correction is right, and I verified the premise exactly.** The consequence for a release body is the one `:7861` draws and I endorse in §4: **provenance is not a property a log can carry for these rows, so a Σ either restricts to a row whose producer has a `README` saying `LEAD` — or it recompiles. There is no third option, and printing `[L]` on an `AMBIGUOUS` row would be an assertion no file supports.** Note that my own §0.2 table labels `[A312]`, `[S114]`, `[S115]` `[L]` — that label comes from round 38's prose (`:7813`, "Log archived as **LEAD**") plus the `lead_gate_` filename prefix, **not** from any byte inside the log, and it is exactly the kind of claim D1 warns about. I say so here rather than let the table imply otherwise.

### D5 — **the metric defect is real, the correction is arithmetically wrong, and the tool's column is mislabelled** (partly verified, **numeral corrected**)

**What round 38 originally wrote** (`:7752`): `Round148` **26/26**, **18** axiom-free. **What the corrigendum says** (`:7840`): "26 rows = 23 theorem rows + 3 `def` rows, so the zero-axiom count is **16 theorems** (+2 `def : Prop` rows that print 'does not depend on any axioms'…)"; and `:7857`: "`Round148`'s correct line is **26 printed rows / 23 theorem rows / 16 zero-axiom theorems / 18 zero-axiom rows (2 of them `def : Prop`)**".

**What I measured, name by name, from the log and the source.** The log's 26 rows split `18` zero-axiom + `8` `[propext, Quot.sound]`. Of the 18 zero rows, **3 are not theorems**, and they are *all three* non-theorems in the file:

```
'LangtonsAnt.Round148.r148_threshold_def'          does not depend on any axioms   -- row  1  (def : State → Nat)
'LangtonsAnt.Round148.r148_blank_dominates'        does not depend on any axioms   -- row 16  (def : Prop)
'LangtonsAnt.Round148.r148_cross_word_global_open' does not depend on any axioms   -- row 26  (def : Prop)
```

and `r148_threshold_def` is declared `def r148_threshold_def (w : State) : Nat` (`Round148:89`) — **not** a `def : Prop`. So:

> **`Round148`, corrected: 26 printed rows = 23 theorem rows + 3 non-theorem rows; 18 zero-axiom rows = 15 zero-axiom theorems + 2 `def : Prop` + 1 `def : State → Nat`; `choice` 0.**

**The correct number is 15, not 16.** `23 − 15 = 8` taxed theorem rows, and `15 + 8 = 23` closes on the theorem rows alone; the Lead's `16` requires only 7 taxed theorem rows while the log has 8. The error is small, it is in the *right direction*, and it is in the corrigendum whose entire subject is **counting the right kind of object** — which is why it is recorded here with the log's own line numbers rather than as a remark.

**And the tool's column name is the mechanism.** `:7847`–`:7855` prints a column headed `def-Props-printed`, whose value for `Round148` is **3**. Three is the right count of *non-theorem rows*; it is the wrong count of *`def : Prop` rows*, because `r148_threshold_def` returns `Nat`. The Lead's prose then read the tool's `3` and wrote "2 `def : Prop` + 1 more", losing one from the theorem total. **A column named after a kind, filled by a test for a different kind, propagated one error and then caused another.** The fix is a rename (`non_theorem_rows_printed`) and one line of prose; the arithmetic fix is `16 → 15`.

### D2 — **substance right, line number wrong by one** (verified; citation corrected)

`:7841` says the digest and line count are at "`F9_ROUND37.md:458`". Measured: `grep -n '714c7f60' research/F9_ROUND37.md` → **`:459`**. Line 458 is the second `<command>` line; line 459 is `<md5>: 714c7f60f78f5968d3451cdfac2eb6a5   150 lines   (both runs)`. The predecessor's citation (`DELTA_V10` §0.3, §2 L8: "`research/F9_ROUND37.md:459`") was **correct**, and the corrigendum moved it to a wrong line while correcting something else.

**The substance of D2 is right and I verified it independently:** no site in the repository cites the *filename* `fam_census_round37.all.log`; both sites print a digest and a line count only; and `find` over the repo and `/tmp` for either digest finds nothing. **The correction should read `:459`.**

### D4 — **three non-audit lines, exactly as described** (verified)

`head -3 research/gate-logs-2026-12-10-round37/gate_CaseI103Family19Band0PerClause.log` → `10`, `10`, `20`; `wc -l` → **59**; audit rows → **56**. `:7842` has this right, including the framing ("a real parser hazard"). Any `grep -c` over that log that is not anchored on the row shape over-counts by 3 — and this is the **second** log-side counting trap in three rounds (round 37's was the docstring occurrence of the phrase `#print axioms`; round 39 hit a third and caught it — `Round149:57` mentions `#print axioms` in prose, so `grep -c` gives **159** where the audit block has **158**, and I re-measured both).

### D6 — **substance right, line number wrong, and this one regressed a correct citation** (verified; citation corrected)

`:7842` places the offending docstring at **`A310:749`**. Measured: `grep -n 'BREAKS' A310CutFreeEightTwelveRepair.lean` → **`:15`** and **`:752`**; `sed -n '749p'` is `rw [a310_cutFree8_L8, …]`, a tactic line. The docstring is at **`:752`**, which is where the predecessor put it. So **D6's line number is wrong, and it was wrong in the act of correcting a correct one** — the same failure mode as D2, twice in one table, both times by reading a range (`"read A310:745–760"`, which is honest) and then quoting a point inside it.

The **substance** of D6 is right and I confirm it: `:752` reads "**The doubling law BREAKS at `L = 11`** (the step `11 → 12`)", the theorem is `a310_eight_doubling_breaks_at_L12` (`:756`), and the parenthetical alone is correct. Recorded and **not fixed** — fixing a word would change the md5 of an accepted module, which is a worse trade than a prose slip inside an accepted file.

### 3.4 Twenty defects found this lane and **not** counted among the six

Arithmetic, archival or prose — none mathematical, none edited here.

| # | defect | measured | where |
| :-: | :--- | :--- | :--- |
| **D7** | **The census run has no bytes, for the second consecutive round** | `F9_ROUND38.md:514` reports `3aea5907…` / 208 lines; that digest occurs in exactly one file on disk — the note itself. Round 37's `714c7f60…` (150 lines) is still absent. The **script** md5 `4fb77741…` is verified | §0.3; `:7504`, `F9_ROUND38.md:514` |
| **D8** | **Two withdrawn claims are still shipped in the archive file they are about.** The round-37 `README.md` (40 ls, md5 `6c3ea9c62e401d2f21e950bee3f07ed1`) still says of `gate_BP151…log` "**12 `Classical.choice`** (**unreported in round 37**)" — the claim E3 withdrew — and still says of `gate_Round148…log` "26/26 rows, **18 axiom-free**" — the number D5 corrected | both quotes verbatim from the README's 8-row table; the corrigenda that contradict them are at `:7844` and `:7857` | `round37/README.md:23`, `:26` |
| **D9** | **Round 38's own archive has no `README`,** so round 38's rule 3 ("every log in `research/gate-logs-*` is labelled") is unsatisfied by the round that adopted it | `ls research/gate-logs-2026-12-10-round38/` → **3 files**, no `README.md`. Round 37 and round 39 both have one; round 38 does not | §4.2 |
| **D10** | **`[R149]`'s probe is `[?]`, but the file's `CEILING` and round-39's prose both lean on it.** The header's `688 / 386 / 152 / 0` come from `/tmp/r149/probe.py`, which exists **only in `/tmp`** — no archive, no digest, no line count. The four numbers are the file's stated reason for choosing 8-word chunks | `/tmp/r149/` exists and holds `probe.py`; `find research -name '*r149*'` → empty | §2 L1 |
| **D11** | **A paper lane printed a filename that no site cites.** `[D10]` §0.3 gives the round-37 census log the path `fam_census_round37.all.log`; neither `F9_ROUND37.md:459` nor `CAMPAIGN_STATE:7504` names it, and no file with that name or that digest exists. **My lane's defect, one delta old** | `grep -rn 'fam_census_round37' research/ scripts/` → 8 hits, **none** of them that filename | §2 L10; §3 D2 |
| **D12** | **`Round147` — a `REJECTED` file — was rewritten after its rejection, in violation of round 38's own rule 2.** 2,609 ls / 636,455 B / `ca74da31ce4c` at verdict → **5,282 ls / 723,562 B / `77d2c5844999` / mtime 19:11**; `#print axioms` **268 → 492**. The corpus the verdict was issued against no longer exists, so "no numeral of `Round147` is quotable" must now be stated **against two different byte strings**, and the archived memcap log's error sites (`:564`–`:855`) point into different content | `md5sum`/`wc -l`/`stat` on the one file; `grep -c '^#print axioms'` → 492 | §header 2; `:7800` rule 2 |
| **D13** | **A `REJECTED` log was renamed mid-round, and a paper citation still uses the old name.** `REJECTED_Round147_lane_memcap100.log` → `REJECTED_Round147_memcap100.log`, md5 unchanged `0828fe73…`; the round-37 delta's §SELF-MEASURE command 5 prints the old name and the round-37 delta is a published artifact | `ls` of `round37/` (8 entries, no `_lane_` file); `md5sum` → `0828fe73c0fb39b01f73ef8775e79a4f` | §header 3 |
| **D14** | **`Round149` cites `Round139`, which has no `.olean`.** The `CEILING` says the `11 ≤ N` reading needs a gated `Round139` and that module "has no `.olean` in the tree", so the module's own strongest consequence is deferred to a module nobody has built. Nothing wrong with the module; everything wrong with a release body that says "the corridor's lower end is settled at 10" without the second half | `Round149:44`–`:49`; `find . -name 'Round139*.olean'` → empty | §2 L1 |
| **D15** | **The two count tables disagree in labels, not in values, on the same `N`.** `F9_ROUND38.md:303` calls `1,544` "`rofL ≤ 1`"; `Round149:26` calls `688` "`rofL ≤ 1` (fixed d)". Both are right; `4 × 386 = 1,544` and `4 × 688 = 2,752`. Neither sentence names its denominator | measured pair; §2 L9 | §2 L9 |
| **D16** | **`[A312]`'s heading over-claims by one word.** "A311's bare `def : Prop` is closed" (`:7807`) — `A311` has **two** bare `def : Prop` (`:310`, `:348`) and four `def … : Prop` in all; `A312` closes one and does not mention the other (`grep -c` = 0) | `grep -nE 'def .*: *Prop' A311` → 4 lines; §2 L2 | §2 L2 |
| **D17** | **`[CI105]`'s `4` vs `3`.** Round-38/39 prose says "three bare `def : Prop`" (right); `grep -cE 'def … : *Prop'` on the file returns **4**, the extra being `ci105Band0Holds (t : Int) : Prop` (`:986`), a parameterised predicate. A release body quoting the `grep` number would over-state the obligation count | `grep -nE 'def .*: *Prop' CaseI105` → 4 lines, one with a parameter | §2 L7 |
| **D18** | **The `choice` ledger stops at round 37.** `:7767` says "16 `Classical.choice` rows (BP151 12, CaseI104 4)" and no round-38 sentence adds `[R149]`'s **15**; the campaign's `choice` total over the seven modules accepted in rounds 37–38 is **31**, first printed here | 15 from `grep -c Classical.choice gate_Round149.log`; 16 from `:7767` | §0.2 |
| **D19** | **`CaseI96` is family 19, not 18** — a provenance error carried in the module registry that `[CI105]`'s header records and round-39 accepts (`:7915` "a provenance correction I accept"). It is the **third** Case-I family misidentification in five rounds, and the first one caught by the lane rather than by a census | `CaseI105` header, quoted at `:7915` | §2 L7 |
| **D20** | **`research/CAMPAIGN_STATE.md` is still untracked.** Round 37's D7, unchanged: the entire campaign record — now **7,940 lines / 1,259,804 B** — lives only in the working tree, unversioned, while every other artifact is byte-hashed in a delta that cites it | `[转述]` from `:7890` (round 39 records the standing untracked set); I ran no `git` command | `:7890` |

D7–D12 are the release-relevant ones. **D8 is the one that matters most**: two corrections were issued in the record and the archive they correct still ships both errors, in a 40-line file that a reader of `gate-logs-2026-12-10-round37/` will open **before** they open a 7,940-line ledger. A corrigendum that changes a ledger and not the artifact is a corrigendum a downstream reader never sees.

---

## 4. Σ appendix

### 4.1 Method

```
lines   : wc -l <module>
bytes   : stat -c%s <module>
md5     : md5sum <module>
thm     : grep -cE '^(private |protected )?(theorem|lemma) ' <module>
prints  : grep -c '^#print axioms' <module>          # anchored; prose mentions excluded
defProp : grep -cE '^[[:space:]]*(noncomputable )?def +[A-Za-z0-9_]+.*: *Prop' <module>
rows    : grep -cE "^'[^']+' (does not depend on any axioms|depends on axioms:)" <log>
zero    : grep -c  'does not depend on any axioms' <log>
choice  : grep -c  'Classical.choice' <log>
split   : grep -oE 'axioms: \[[^]]*\]|does not depend on any axioms' <log> | sort | uniq -c
NAME-KIND: one python3 heredoc (§SELF-MEASURE 5): every log row's *name* is matched
           against the module's own `def`/`theorem`/`lemma` declarations, because
           `grep -c` cannot tell a zero-axiom theorem from a zero-axiom `def`.
```

Module-side counts are mine. Log-side counts are only as good as the log, and the log is only as good as its **provenance label** — which, per D1, no byte records for four of the round-37 rows; the five round-38/39 rows labelled `[L]` in §0.2 rest on a `README` (**round 39**) or on prose plus a filename prefix (**round 38, and D9 says that archive has no README**).

### 4.2 Table A — the five accepted `.lean` lanes, every cell measured, plus the name-kind split

| lane | module | lines | bytes | thm | prints | `[]` | taxed | `choice` | `def`-rows printed | `sorryAx` |
| :-: | :--- | -: | -: | -: | -: | -: | -: | -: | -: | -: |
| P1 | `[R149]` | 1,278 | 48,532 | 158 | 158 | **1** | 157 | **15** | 0 | 0 |
| P2 | `[A312]` | 216 | 9,348 | 16 | 16 | **11** | 5 | 0 | 0 | 0 |
| P4 | `[S114]` | 345 | 15,721 | 15 | 15 | **7** | 8 | 0 | 0 | 0 |
| P5 | `[S115]` | 313 | 15,159 | 23 | 23 | **5** | 18 | 0 | 0 | 0 |
| P7 | `[CI105]` | 1,208 | 47,662 | 120 | 120 | **7** | 113 | 0 | 0 | 0 |
| **Σ(5 of 5)** | — | **3,360** | **136,422** | **332** | **332** | **31** | **301** | **15** | **0** | **0** |

`31 + 301 = 332` closes on the **theorem** rows, not on the printed rows, and the two are equal here only because **every printed row in all five modules is a `theorem`** — the `def`-rows column is `0` for all five, which is the check `[R148]` fails and `[A310]`/`[A311]`/`[BP151]`/`[CI103]`/`[CI104]` pass (§SELF-MEASURE 5). So this Σ is legal **and** it is a Σ of theorems, which is the distinction round 38's D5 established and round 38's own correction then lost.

### 4.3 Table B — `[L]`-only, and one archive whose README says so

Round 38's rule 3 restricts a Σ to Lead rows. Two archives state provenance **in a README**: round 39 (both rows `LEAD`, with the reason) and round 37 (two `LEAD`, four `AMBIGUOUS`, and the correction that produced `[A]`). Round 38 has **no README** (D9). So the strictest release-legal sum available from a document is over the two round-39 rows:

| domain | lines | bytes | thm | prints | `[]` | taxed | `choice` | `sorryAx` |
| :--- | -: | -: | -: | -: | -: | -: | -: | -: |
| `[R149]` + `[CI105]`, **2 of 5** | **2,486** | **96,194** | **278** | **278** | **8** | **270** | **15** | **0** |

`1,278+1,208 = 2,486`; `48,532+47,662 = 96,194`; `158+120 = 278`; `1+7 = 8`; `157+113 = 270`; **`8 + 270 = 278`**; `choice 15 = 15 + 0`.

And the refusal that follows from it, printed as its own cell:

> **`Σ(5 of 5, axiom columns)` → REFUSED as release-legal (three of the five rows are `[L]` by prose, not by a README).** Their numbers are measured and printed in Table A; they may enter a *round* Σ, and this document's Table A is a round Σ. They may not enter a *release* Σ. This is not a claim that the three logs are lane logs — round 38's D1 showed that **no byte can settle it**, so a release body may not print a sum whose weakest input is a label with no archive-level statement behind it.

### 4.4 Table C — the two carried acceptances, as round 39 gated them

| lane | module | md5 (source) | prints | zero-ax thm | `choice` | `def`-rows | wall | verdict | prov |
| :-: | :--- | :--- | -: | -: | -: | -: | -: | :-: | :-: |
| P1 (r38) | `[R149]` | `6bfa83d24ef6306c85ebbc17499e55d0` | **158/158** | 1 | **15** | 0 | **1350 s** | **PASS** | `[L]` |
| P7 (r38) | `[CI105]` | `faee13b03ef92b1e6743f818809f30dd` | **120/120** | 7 | 0 | 0 | 6 s | **PASS** | `[L]` |
| **Σ(2 of 2)** | — | — | **278** | **8** | **15** | **0** | — | — | `[L]` |

**Both md5s are byte-identical to the values the Lead's round-39 README prints, and both were recomputed by me in this pass** — that is the one thing a paper lane can do for a gated row: confirm the source bytes have not moved since the gate. **Both are gated by the Lead on the bytes**, with `EXIT=0`, zero errors, zero warnings, zero memory-cap messages, and a source md5 stable before == after (`round39/README.md`, 1,156 B). **Duration `1350 s` is `[转述]`** — no log records wall clock.

**What Table C is not.** It is **not** a release Σ: the two rows are LEAD, but a release Σ also needs the four `v0.3.1` gate rows recompiled **in the release pass**, and §5.2 still prints `—` for those. It is also not round 39's own work — both lanes were dispatched by round 38 (`:7783`, `:7789`) and gated after it closed (`:7892`). Attributing them to round 39 would make round 39 look like it had a result.

### 4.5 Round 37's five rows, re-measured this pass, so §5's gate table is not a copy

The four `v0.3.1` gate rows plus `[A310]`'s sibling — re-read from the archived logs and re-digested, not carried:

| module | lines | bytes | thm | prints | `[]` | taxed | `choice` | `def`-rows | log md5 |
| :--- | -: | -: | -: | -: | -: | -: | -: | -: | :--- |
| `[A310]` | 964 | 59,188 | 134 | 134 | **0** | 134 | 0 | 1 (`:785`, not printed) | `9e36955a2ce9` |
| `[A311]` | 426 | 18,963 | 29 | 29 | **12** | 17 | 0 | 0 | `b744fa1c6206` |
| `[BP151]` | 448 | 22,162 | 23 | 23 | **2** | 21 | **12** | 0 | `80bdd90eaf6d` |
| `[CI103]` | 646 | 34,444 | 56 | 56 | **52** | 4 | 0 | 0 | `58a80bf16909` (59 ls / 56 rows, D4) |
| `[CI104]` | 456 | 23,216 | 15 | 15 | **8** | 7 | **4** | 0 | `0e545ccc41a6` |
| `[R148]` | 405 | 18,002 | 24 | 26 | **15** | 8 | 0 | **3** (`:89` Nat, `:273` Prop, `:373` Prop) | `9ea2849e73ea` |
| **Σ(6 of 6)** | **3,345** | **175,975** | **281** | **283** | **92 rows / 89 thm** | **191** | **16** | **3** | 6 of 6 |

The round-37 Σ reproduces **exactly** the predecessor's `3,345 / 175,975 / 281 / 283 / 92 / 191 / 16` — same bytes, same logs, one round later — **with one cell changed**: the `92` zero-axiom rows are **89 theorems** once `[R148]`'s three `def` rows are removed from the theorem column. `89 + 3 = 92`, and `15 + 12 + 2 + 52 + 8 + 0 = 89`. **Every one of the predecessor's six cells is arithmetically right as a row count and one of them is one kind of object too wide as a theorem count** — which is D5's whole content, now visible on the round it was discovered in rather than on the row it was discovered by.

### 4.6 What refuses, and why — four distinct refusals, never one blur

| Σ attempted | verdict | reason |
| :--- | :--- | :--- |
| five accepted round-38/39 modules, all columns | **PRINTED** `3,360 / 136,422 / 332 / 332 / 31 / 301 / 15 / 0`, domain `(5 of 5)` | every cell measured this pass; all five printed-row sets are theorem-only |
| the same, restricted to the two rows an archive README calls `LEAD` | **PRINTED** `2,486 / 96,194 / 278 / 8 / 270 / 15 / 0`, domain `(2 of 5)` | the release-legal sum |
| six round-37 modules re-measured | **PRINTED** `3,345 / 175,975 / 281 / 283 / 92 rows / 89 thm / 191 / 16` | every cell measured this pass; **the theorem column is 89, not 92** |
| **ten lanes (including `[A313]`, `[BP152]`, `[F9C38]`, `[GATE38]`, `[D10]`)** | **`Σ REFUSED (invalid domain)`** | two lanes have no file and three have no axiom block; the domain cannot be closed by any measurement, because two of its five remaining members have no `#print axioms` row to count |
| **round 38's `choice` ledger** | **PRINTED `31`** | `16` (round 37, `:7767`) `+ 15` (`[R149]`), both measured; **first printed here** (D18) |
| **the release pass of §5** | **`Σ REFUSED (unmeasured input)`** | the release pass **compiled nothing**; its four gate cells are `—` by construction (§5.2) |
| `A313`, `BP152` | **excluded, not refused** | absence, not invalid measurement: a missing file is a non-row (§1.3) |
| `Round147`'s 492 declarations | **excluded** | `REJECTED`, and its bytes have changed since the verdict (D12); no numeral is quotable from either version |

The four refusals are named separately because they are four different facts: a **missing artifact** (`[F9C38]`'s run), a **missing pass** (§5), an **empty domain** (ten lanes with two absences), and an **invalid object** (`Round147`, twice over). None is repaired by printing the number that would have filled it.

---

## 5. `v0.3.1` — release body, **DRAFT, NOT PUBLISHED**

A draft for the release pass to overwrite from its own logs. Nothing below was published, tagged or deposited, and §5.4 says so in the body itself rather than only here.

### 5.1 Title and one paragraph

> **Langton's Ant — `v0.3.1`: the rank-1 corridor settled at `N = 10`, a width deficit closed as arithmetic, and two lanes that produced nothing**
>
> This release records what the gated modules of rounds 37 and 38 actually prove in Lean 4. The rank-1 corridor's `N = 10` cell is **empty for every state** — `rUsedUpTo s 10 ≤ 1 → revisitCount s 10 ≤ 1` (`Round149`, 158/158 audit rows, 128 kernel `decide` leaves of eight words each, hypothesis inhabited by `twoBlack`) — and `A311`'s bare deficit obligation is closed as a theorem, `|cutFree 5 12| − |cutFree 8 12| = 176`, together with the pure-`Nat` form `2·1376 − 2576 = 176` (`A312`, 16/16). Around them, from round 37: `|cutFree 8 12| = 2576` with the doubling law proved through `L = 11` and refuted at the step `11 → 12` (`A310`, 134/134); **`blank` is not extremal** — the finite dominance conjecture is refuted by kernel witness at `(twoBlack, 56)` (`Round148`); the `k = 6` width mechanism is a universal parity theorem (`A311`); family 19's band 0 is closed per clause (`CaseI103`); family 17's band-1 recurrence composes and its east slice proves its own closure fails (`CaseI104`); B′'s sign fibers are counted exactly for all `m` (`BP151`); and from round 38, candidate-geometry parity is proved **necessary and not sufficient** (`S115`), the layer table's minimal periods are **derived** rather than asserted (`S114`), and family 18's 54 clauses are booked at `t = 4` and `t = 5` (`CaseI105`). **No front closes. No family is proved.** Two lanes of round 38 produced no file at all (`A313`, `BP152`) and round 37's second `REJECTED` module, `Round147`, contributes no numeral.

### 5.2 The gate table, with `—` in the column the body does not own

Values re-measured this pass from the archived logs (§4.5); the last column is the one that decides whether this table may ship.

| gate item | module | printed | `[]` | `choice` | `sorryAx` | log I read | prov | **release-pass compile** |
| :--- | :--- | -: | -: | -: | -: | :--- | :-: | :-: |
| `L = 1` refutation is kernel | `A308` | **6/6** | 0 | 0 | 0 | `lead-recheck36/gate_A308…log` | `[L]` | **—** |
| Front C ladder not self-capped | `Round146` | **13/13** | 4 | 0 | 0 | `lead-recheck36/gate_Round146…log` | `[L]` | **—** |
| B′ half-mass identity | `BP150` | **16/16** | 2 | 0 | 0 | `lead-recheck36/gate_BP150…log` | `[L]` | **—** |
| `n = 8` obstruction is kernel | `A310` | **134/134** | 0 | 0 | 0 | `round37/gate_A310…log` | `[L]` | **—** |
| **Σ** | — | **Σ REFUSED (unmeasured input)** | — | — | — | — | — | **— ×4** |

**Why every gate cell is `—` in the last column, and why the Σ still refuses after round 38.** The four numbers are right and their module bytes are unchanged — I re-digested all four this pass and the six module md5s in §4.5 match the round-36/37 citations exactly. But the campaign's rule, adopted in round 38 (`:7801` rule 3) and enforced by refusal before that, is that *a Σ may contain only rows measured in the same pass that writes the sentence*. **This pass compiled nothing.** The four numbers therefore travel as `[转述: log]`, and the Σ prints `Σ REFUSED (unmeasured input)` until one Lead pass recompiles the four items, writes this table from that pass's logs, and replaces the four `—` with four log rows.

**What round 38 added to this table, and it is a subtraction, not an addition.** Round 38's D1-withdrawal (`:7861`) removed the "two accepted rows have no Lead compile" blocker as unsupported. What remains is narrower and unmeasurable: **provenance attribution from bytes alone** (D1). The fix is procedural and it is already in the checklist (§5.5): the release pass recompiles and prints `—` for anything else, which makes provenance moot rather than asserted. That is the right resolution, and it is the one difference between round 37's §5.2 and this one: the `—` are no longer a placeholder for a missing compile, they are the **mechanism by which the table stays honest**.

### 5.3 The four sentences the body may not bend

1. **No front closes, and no family is proved.** Not "the corridor is settled": `N = 10` is settled, `N ≥ 11` is not, and the global statement is a bare `def : Prop` (`[R149]:1087`). Not "family 18 is essentially done": 54 clauses at two `t` values is a table, and `[CI105]` says in three places that it is a count of declared clauses.
2. **Three lanes produced nothing, and they are of two different kinds.** `A313` and `BP152` are **absences** — no file, no numeral, and no inference either way. `Round147` is a **`REJECTED`** — and its bytes have changed since the verdict (D12), so "no numeral is quotable" now has to be said twice, against two byte strings, or not at all.
3. **The `43/64` line inherits an assumption.** `2576` is exact **given** `a296_toBlock = (r,r,r,r)` — four identical rows — and **nothing in this campaign derives that transport from an ant trajectory**. Unchanged since `A296`; a release that omits it is marketing.
4. **`choice` is now part of the Ledger.** Round 37's modules carry **16** `Classical.choice` rows and round 38's carry **15** (`[R149]` alone), for **31** over the seven accepted modules of the two rounds. The campaign's rule permits it (Lean core, not a custom `axiom`); the campaign's preference is choice-free where reachable; and `[R149]` is the module that makes "Front C is choice-free" a false sentence.

### 5.4 Identifiers, unchanged

**Concept DOI `10.5281/zenodo.24973140`** and **version DOI `10.5281/zenodo.25035696`** are **UNCHANGED** — neither re-minted, neither re-versioned, no new Zenodo record. `v0.3.1` is **not tagged**; `v0.3.0`'s immutable tag and its record stand. The body must say **"no GitHub Release, no Zenodo deposit, this draft"** in the body text, because a DOI in a draft reads as a claim that something was deposited. `gh` is authenticated as `Aether-254` and there is no Zenodo token in the environment (`:7779`, `[转述]`); that is a user-held secret, not a lane's to improvise.

### 5.5 The release pass's checklist (six lines, all mechanical)

1. `bash scripts/gate_one.sh <dir> <File.lean>` for `A308`, `Round146`, `BP150`, `A310`, writing into a **fresh** `research/gate-logs-2026-12-11-release311/`, with the md5 of each `.lean` recorded beside its log **and a `README` that states `LEAD`** — because round 38's archive has none (D9) and D1 is unsettled without one.
2. Re-measure the four printed-row counts in **both** emitted forms (§4.1 `rows` and `split`), and print `thm` beside `prints`, and `def`-rows beside both — `A308` prints 6 for 5 theorems and `R148` prints 26 for 24, in opposite directions, and a **name-kind split** is required to tell a zero-axiom theorem from a zero-axiom `def` (D5).
3. Replace all four `—` in §5.2 with log rows; then, and only then, replace `Σ REFUSED (unmeasured input)` with `Σ(4 of 4)`.
4. If any of the four fails, **the release does not ship**, and the body says which row failed.
5. Do **not** derive the module rows from lane logs to fill the table; if a module row is wanted in the body, compile it in the same pass or leave it out.
6. **Re-read `research/gate-logs-2026-12-10-round37/README.md` and correct its two stale rows** (`:23` "unreported in round 37"; `:26` "18 axiom-free") before citing that directory in the body — a release that links an archive still carrying two withdrawn claims inherits them (D8).

---

## 6. One licensed sentence

The following is the **only** sentence in this document offered as an externally quotable conclusion from round 38. Everything in §2 is conditional on its stated hypotheses and on the reader accepting the kernel; nothing in §3, §4, §5 or §7 is included, and **no numeral from `A313`, `BP152` or either version of `Round147` appears in it**.

> In round 38 the rank-1 corridor of Langton's Ant was settled at `N = 10` for **every** state — `rUsedUpTo s 10 ≤ 1` implies `revisitCount s 10 ≤ 1`, with the hypothesis inhabited and the bound attained by `twoBlack` (`Round149:1036`, `:1095`, 158/158 audit rows) — and `A311`'s bare deficit obligation was closed as a theorem, `|cutFree 5 12| − |cutFree 8 12| = 176`, alongside the pure-`Nat` identity `2·|cutFree 8 11| − |cutFree 8 12| = 176` (`A312:73`, `:63`, 16/16 audit rows).

**Trust note, stated because the sentence must be quotable without it.** Both halves rest on a **`[L]`** log I read in this pass — `round39/gate_Round149.log` (158 rows, md5 `d58fffa225194b448fb6ad84a835b1ccd`, 1 axiom-free, 15 `choice`, 0 `sorryAx`; and `round39/README.md` states the producer) and `round38/gate_A312…log` (16 rows, md5 `a822a9e476826f05961bc5735bd31ca9`, 11 axiom-free, 0 `choice`, 0 `sorryAx`; provenance `LEAD` by round-38 prose and `:7813`, **not** by a README — D1, D9) — **and** on the Lead's compile of the source bytes, whose md5 I recomputed and which equals the README's: `6bfa83d24ef6306c85ebbc17499e55d0` and `34a8e3a54f366b56c70e4c6663b7c57a`. The `Round149` half has `134` rows at `[propext]`, `8` at `[propext, Quot.sound]`, `15` at `[propext, Classical.choice, Quot.sound]` and `1` at `[]`; the `A312` half has `11` at `[]`, `1` at `[propext]`, `4` at `[propext, Quot.sound]`. A reader who requires a same-pass compile must treat both halves as `PASS (log, rounds 38–39) pending §5.5`, and that is the only qualification either half needs.

**What the sentence does not say, explicitly.** It does **not** say any front is closed or any family proved. It does **not** say the corridor is empty at `N = 11` or `N = 12` — those are `[F9C38]`'s arithmetic, not kernel statements, and `[R149]`'s own `CEILING` defers the `11 ≤ N` reading to a `Round139` that has no `.olean` in the tree (D14). It does **not** say `N = 10` is the corridor's *lower* end — `[R149]` proves the cell empty at 10 and, via `r149_counterexample_not_ten`, that an inhabitant is not at 10; the lower end needs the missing half. It does **not** say `A311`'s mechanism obligation is closed (`A311:348` is untouched, D16), nor that `n = 8, L = 13` is anything, nor that `n = 5` and `n = 8` agree above `L = 11`. It says two finite things at two named widths and one named horizon, and nothing else.

---

## 7. UNVERIFIED — what round 38 did **not** settle

- **`A313` (`n = 8, L = 13`) and `BP152` (B′ second moment).** Both `[M]` (§1.3). No numeral, no witness, and the F9 prediction `5152` is **unarbitrated**: round 38's own conflict rule (`:7805`) never fired because there was nothing to compare against. Round 39 re-dispatched both under new names (`A314`, `BP153`), so a reader following the round-38 brief will find no file.
- **`Round147`, twice over.** `REJECTED` at **2,609 ls / `ca74da31ce4c`**; now **5,282 ls / `77d2c5844999`** on disk (D12). Zero audit rows in the archived memcap log, and the archived line numbers now point into different content. Nothing quotable from either string.
- **`[F9C38]`'s run bytes** (§0.3, D7) — absent for the **second consecutive round**. Consequently the `n = 8` `L = 13/14` predictions, the 176-word classification, and family 18's prefix table are **reported** numbers here, not measured ones. The script's own md5 is verified; the output's is not.
- **`[R149]`'s probe** (D10) — `688 / 386 / 152 / 0` are `[?]`: `/tmp/r149/probe.py`, no archive, no digest. The two numbers that matter are cross-checked **independently** against `[F9C38]` (`4 × 386 = 1,544`, corridor `= 0`), which is why §6's sentence does not lean on the probe.
- **`[GATE38]`'s selftest, aggregates and flip controls** — I ran no tool. `SELFTEST_PASS=45/45`, `AGGREGATE_6`, and the `SIGMA_MEMORY_RULE_DEMO` are `[转述]`.
- **Any lane verdict for F8, F9, F10 in round 38** — **none was issued** (`:7882` labels them "settled" and stops there). All three are **UNVERIFIED** here; I do not issue verdicts.
- **The provenance of `[A312]`, `[S114]`, `[S115]`** — `[L]` by prose and filename prefix, `AMBIGUOUS` by the standard round 38 itself adopted (D1), and round 38's archive has no README to break the tie (D9).
- **`a311_deficit_mechanism_open`** (`A311:348`) — bare, and `A312` does not mention it (D16). The second bare `Prop` in `A311` remains open and unowned.
- **Families 16, 17, 18, 19, 20, 21 — all unproved.** `[CI105]` is family 18's clause table at two `t` values; `[CI104]` is one slice of family 17's band 1 and proves its own closure fails; `min_t = 5` remains a property of an extrapolated, non-BFS-cross-checked table.
- **`r148_cross_word_global_open`** (`:373`) and **`r149_unicyclic_revisit_le_one_open`** (`:1087`) — both bare; the first is **false** and no theorem states its negation.
- **The transport assumption** `a296_toBlock = (r,r,r,r)` — undischarged, and it is the single sentence carrying every Front-A number.
- **`research/CAMPAIGN_STATE.md` is untracked in git** (D20, `[转述]` from `:7890`): now 7,940 lines / 1,259,804 B, living only in the working tree. Not a mathematical gap; a single-point-of-failure a release would make permanent.
- **Daytona**: fifteenth consecutive zero-new-data round (`:7891`, `[转述]`); not cited as a result anywhere above.

---

## 8. Publication status — **NOT-PUBLISHED**, and the reason is now a measurement

**Nothing was published this round. No GitHub Release. No Zenodo deposit. No tag. No DOI minted or re-versioned.** Concept DOI `10.5281/zenodo.24973140` and version DOI `10.5281/zenodo.25035696` are **unchanged** and remain the current pointers to `v0.3.0`'s record.

The reasons, written as the facts they are:

1. **The four `v0.3.1` gate rows are `[L]` logs from a previous pass**, and the campaign's rule forbids a Σ over rows not measured in the pass that writes the sentence. §5.2 prints all four `—` in the column that matters and its Σ refuses. One recompile pass closes this; until it runs, a release would ship a table whose sum the campaign has already decided is illegal.
2. **Provenance is undecidable from the bytes for three of round 38's five accepted rows** (D1, D9). This is not a doubt about the numbers — they are measured in §4.2 — it is that a Σ may not print `[L]` over a row whose archive carries no statement of who ran the compile.
3. **Two corrigenda were issued and not propagated** (D8): the round-37 archive's `README.md` still prints "unreported in round 37" for `BP151`'s `choice` count, which `:7844` withdraws in bold, and still prints "18 axiom-free" for `Round148`, which `:7857` corrects. A release that links that directory links both errors.
4. **A `REJECTED` file's bytes changed after its verdict** (D12), against the round's own rule 2. A release body that says "no numeral of `Round147` is quotable" would now be making a claim about a file that no longer exists in that form.
5. **Round 38 has no rejection and two absences**, which is a different thing to report than either of the last two rounds and would make a release note's "what failed" paragraph the only paragraph in the campaign that says *nothing arrived*.

A release is a Σ. This round produced the settlement of round 38's ten lanes, the re-measurement of all six of the Lead's corrigenda, and the body **draft** — including its own refusal — and deliberately not the artifact. `v0.3.1` ships when §5.5 runs and the four `—` are gone; the deliverable of *this* lane is that the ship cannot leave with a `—` in it, **and that the record's own corrections have been checked rather than trusted.**

---

## SELF-MEASURE

Every number in this document that is not marked `[转述]` came from one of the twelve commands below, run against the working tree at `2026-12-10 20:15–20:17 +08:00`. Outputs are verbatim except for column alignment.

**1 — module bytes: the five accepted, the two absences, and both versions of the rejected one**

```
$ for f in <the five modules>; do printf "ln/bytes/md5"; done
Round149RankOneCorridorTenRepair.lean     ln=1278 B=48532  md5=6bfa83d24ef6306c85ebbc17499e55d0
A312CutFreeEightDeficitIdentity.lean      ln=216  B=9348   md5=34a8e3a54f366b56c70e4c6663b7c57a
S114LayerTablePeriodOneExclusion.lean     ln=345  B=15721  md5=104b020132ac011ff73a994fc5b69c81
S115CandidateGeomSufficiencyProbe.lean    ln=313  B=15159  md5=d0cd2865aef758c5a1aa4e24abad761f
CaseI105Family18Q8ClauseTable.lean        ln=1208 B=47662  md5=faee13b03ef92b1e6743f818809f30dd
Round147UnicyclicRankOneWindow.lean       ln=5282 B=723562 md5=77d2c5844999cdce8da9f0382ead1be4   # D12 (was 2609/636455/ca74da31ce4c)

$ find . -name 'A313*'  ; find . -name 'BP152*'
(empty ; empty)
```

**2 — theorem / anchored-print / `def : Prop` counts per module (the `#print` count is `^`-anchored, which is what fixes the 159-vs-158 trap)**

```
$ for m in <eleven modules>; do grep -cE '^(private |protected )?(theorem|lemma) ' $m;
    grep -c '^#print axioms' $m; grep -cE '^[[:space:]]*(noncomputable )?def +[A-Za-z0-9_]+.*: *Prop' $m;
    grep -c '#print axioms' $m; done
Round149…  thm=158 prints=158 defProp=1 printAny=159   # the extra occurrence is prose at :57
A312…      thm=16  prints=16  defProp=1 printAny=17    # prose at :42
S114…      thm=15  prints=15  defProp=2 printAny=16    # prose at :25
S115…      thm=23  prints=23  defProp=2 printAny=23
CaseI105…  thm=120 prints=120 defProp=4 printAny=120   # 4 with `: Prop`, 3 of them BARE (:1052/:1063/:1074)
Round148…  thm=24  prints=26  defProp=2 printAny=27
BP151…     thm=23  prints=23  defProp=0 printAny=24
CaseI103…  thm=56  prints=56  defProp=1 printAny=56
CaseI104…  thm=15  prints=15  defProp=4 printAny=15
A310…      thm=134 prints=134 defProp=1 printAny=135
A311…      thm=29  prints=29  defProp=4 printAny=30
```

**3 — the five round-38/39 gate logs, and the two round-37 gate logs §4.5 re-measures**

```
$ for l in <logs>; do ln/rows/zero/dep/choice/sorry/memcap; done
round39/gate_Round149.log                      ln=158 rows=158 zero=1   dep=157 choice=15 sorry=0 memcap=0
round38/gate_A312….log                         ln=16  rows=16  zero=11  dep=5   choice=0  sorry=0 memcap=0
round38/lead_gate_S114….log                    ln=15  rows=15  zero=7   dep=8   choice=0  sorry=0 memcap=0
round38/lead_gate_S115….log                    ln=23  rows=23  zero=5   dep=18  choice=0  sorry=0 memcap=0
round39/gate_CaseI105.log                      ln=120 rows=120 zero=7   dep=113 choice=0  sorry=0 memcap=0
round37/gate_Round148….log                     ln=26  rows=26  zero=18  dep=8   choice=0  sorry=0 memcap=0
round37/gate_CaseI103….log                     ln=59  rows=56  zero=52  dep=4   choice=0  sorry=0 memcap=0

$ md5sum round38/*.log round39/*.log
a822a9e476826f05961bc5735bd31ca9  gate_A312CutFreeEightDeficitIdentity.log
e20fafb81d884c22eaeb63780cbd6079  lead_gate_S114LayerTablePeriodOneExclusion.log
ba8fd85e828b00c1eefaf409151a5924  lead_gate_S115CandidateGeomSufficiencyProbe.log
69f7b78ae45fbd3a2d8f0be5714d635d  gate_CaseI105.log
d58fffa22519b448fb6ad84a835b1ccd  gate_Round149.log
$ ls research/gate-logs-2026-12-10-round38/   # count=3, NO README (D9)
```

**4 — the axiom split per log (`zero + dep` closes on every row)**

```
$ grep -oE 'axioms: \[[^]]*\]|does not depend on any axioms' <log> | sort | uniq -c
R149    134 [propext]  15 [propext, Classical.choice, Quot.sound]  8 [propext, Quot.sound]  1 does-not-depend
A312      1 [propext]   4 [propext, Quot.sound]                    11 does-not-depend
S114                     8 [propext, Quot.sound]                    7 does-not-depend
S115     18 [propext]                                               5 does-not-depend
CI105     1 [propext]  112 [propext, Quot.sound]                    7 does-not-depend
```

**5 — the name-kind split (python heredoc, disclosed): every log row's name vs its declaration kind**

```
$ python3 /tmp/f10_classify.py     # reads eleven (log, module) pairs; writes nothing
Round149….lean   rows=158 thmrows=158 zero=  1 zero_as_theorem=  1 zero_as_def=0
A312….lean       rows= 16 thmrows= 16 zero= 11 zero_as_theorem= 11 zero_as_def=0
S114….lean       rows= 15 thmrows= 15 zero=  7 zero_as_theorem=  7 zero_as_def=0
S115….lean       rows= 23 thmrows= 23 zero=  5 zero_as_theorem=  5 zero_as_def=0
CaseI105….lean   rows=120 thmrows=120 zero=  7 zero_as_theorem=  7 zero_as_def=0
Round148….lean   rows= 26 thmrows= 23 zero= 18 zero_as_theorem= 15 zero_as_def=3
      def-rows among zero-axiom: ['r148_threshold_def', 'r148_blank_dominates', 'r148_cross_word_global_open']
BP151….lean      rows= 23 thmrows= 23 zero=  2 zero_as_theorem=  2 zero_as_def=0
CaseI103….lean   rows= 56 thmrows= 56 zero= 52 zero_as_theorem= 52 zero_as_def=0
CaseI104….lean   rows= 15 thmrows= 15 zero=  8 zero_as_theorem=  8 zero_as_def=0
A310….lean       rows=134 thmrows=134 zero=  0 zero_as_theorem=  0 zero_as_def=0
A311….lean       rows= 29 thmrows= 29 zero= 12 zero_as_theorem= 12 zero_as_def=0
```

**This is the command that produced D5's correction**, and it is the only reason the difference between `16` (the corrigendum) and `15` (the file) is visible: `r148_threshold_def` is declared `def r148_threshold_def (w : State) : Nat` (`Round148:89`), so it is a zero-axiom **`def`** printed in the audit block, and it sits inside the 18 — leaving **15** zero-axiom theorems, not 16. `A310`'s single `def : Prop` (`:785`) is **not** printed, which is why `A310` prints 134 for 134 theorems and is not a counterexample.

**6 — the four `def : Prop` claims, each read at its own line**

```
Round149:1087  def r149_unicyclic_revisit_le_one_open : Prop :=      (BARE, never asserted, not printed)
A312:170       def a312_honesty_boundary : Prop :=                    (BARE, proved by …_holds, not printed)
A311:65/:310/:316/:348   a311_matchAt / a311_deficit_count_identity / a311_cutByOnly6 /
                         a311_deficit_mechanism_open                   (2 parameterised, 2 BARE)
CaseI105:986   def ci105Band0Holds (t : Int) : Prop :=                (parameterised PREDICATE)
CaseI105:1052/:1063/:1074   step_open / no_drift / q8_full_linear_excess  (3 BARE, never asserted)
Round148:89    def r148_threshold_def (w : State) : Nat :=            (NOT a Prop — the D5 mechanism)
$ grep -c 'a311_deficit_mechanism_open' A312….lean     → 0
$ grep -cE '^theorem ci105_clause.*_t4' CaseI105….lean → 54
$ grep -cE '^theorem ci105_clause.*_t5' CaseI105….lean → 54     (54+54+12 = 120)
$ grep -cE '^theorem ch[0-9]+_ok' Round149….lean       → 128    (+30 others = 158)
$ grep -oE 'List.range [0-9]+' Round149….lean          → 10, 11, 128
```

**7 — the corrigenda, re-read at the lines they cite**

```
$ grep -n '714c7f60' research/F9_ROUND37.md research/CAMPAIGN_STATE.md
research/F9_ROUND37.md:459:<md5>: 714c7f60f78f5968d3451cdfac2eb6a5   150 lines   (both runs)   # NOT :458 (D2)
research/CAMPAIGN_STATE.md:7504:… md5 `714c7f60…`, the lane's archived digest …
$ grep -n 'BREAKS' A310CutFreeEightTwelveRepair.lean
15:  BREAKS at `L = 11` (the step `11 → 12`): `2576 ≠ 2·1376 = 2752`.
752:/-- **The doubling law BREAKS at `L = 11`** (the step `11 → 12`):                        # NOT :749 (D6)
$ sed -n '749p' A310CutFreeEightTwelveRepair.lean
  rw [a310_cutFree8_L8, a310_cutFree8_L9, a310_cutFree8_L10, a310_cutFree8_L11]
$ head -3 research/gate-logs-2026-12-10-round37/gate_CaseI103Family19Band0PerClause.log
10
10
20                                                                                          # D4, confirmed (59 ls / 56 rows)
$ grep -n 'OUT=' scripts/gate_one.sh
14:OUT="/tmp/gate_$(basename "$FILE" .lean).log"                                              # D1, confirmed
$ sed -n '7597p;7599p' research/CAMPAIGN_STATE.md
7597:### Round-37 sixth acceptance — P4 `BP151` (**23/23, 2 axiom-free, 12 `choice`**): …
7599:… **`Classical.choice` = 12**, the highest on any B′-adjacent module … counted and reported, not smoothed over.   # E3 withdrawal, confirmed
```

**8 — the two stale rows in the round-37 archive README (D8)**

```
$ wc -l ; md5sum research/gate-logs-2026-12-10-round37/README.md
40 lines ; 6c3ea9c62e401d2f21e950bee3f07ed1
$ grep -n 'unreported in round 37\|18 axiom-free' research/gate-logs-2026-12-10-round37/README.md
23:| `gate_BP151VoltageSignCountExact.log` | AMBIGUOUS | 23/23 rows, 2 axiom-free, **12 `Classical.choice`** (unreported in round 37) |
26:| `gate_Round148RankUsedCrossWordThresholds.log` | **LEAD** (round 37, 5 s) | 26/26 rows, 18 axiom-free, 0 choice |
```

**9 — the census run, searched three ways, found zero times (D7)**

```
$ grep -rl '3aea5907d8a648f752c1e357c3381dec' .
research/F9_ROUND38.md                                            (only hit)
$ find . /tmp -name '*.log' -newermt '2026-12-10 18:40' | xargs md5sum | grep -E '3aea5907|a67522a2'
(no match)
$ find . /tmp -name '*census_round38*'
./scripts/__pycache__/fam_census_round38.cpython-314.pyc
./scripts/fam_census_round38.py
```

**10 — the tools, the predecessor, and the two verifiable footer fields**

```
scripts/gate_round38.py             ln=2295 B=111919 md5=faec9b9c67b4fbf1a9b5237747a5aa53
research/GATE_TOOL_ROUND38.md       ln=598  B=38290  md5=e99d20cd6921222526f21ee2acec8a07
scripts/fam_census_round38.py       ln=1418 B=59569  md5=4fb777416a437ed9ab280b8230db76ac
research/F9_ROUND38.md              ln=652  B=36869  md5=a7a2d07e1b96df58934584fb8765659f
research/PREPRINT_V11_DELTA_V10.md  ln=677  B=82375  md5=98338128b5b4bc29a1a53980e06148ae
$ head -n -3 research/PREPRINT_V11_DELTA_V10.md | md5sum
710a13d886c2498b91eabad605493ade  -                                  # matches V10's own footer and :7833
```

**11 — the Σ arithmetic (integers already printed above, summed here)**

```
5-of-5  lines 3360  bytes 136422  thm 332  prints 332  zero 31  dep 301  choice 15
2-of-5  lines 2486  bytes  96194  thm 278  prints 278  zero  8  dep 270  choice 15
r37-6   lines 3345  bytes 175975  thm 281  prints 283  zero 92 (89 thm + 3 def)  dep 191  choice 16
choice ledger: 16 (round 37, :7767) + 15 ([R149]) = 31
closures: 31+301 = 332 | 8+270 = 278 | 89+3 = 92 | 92+191 = 283 | 89 = 15+12+2+52+8+0
corridor cross-check: 4 × 386 = 1544   |   4 × 448 = 1792   |   4 × 688 = 2752 (labelled differently, D15)
```

**12 — the record's own snapshot, and its two moves inside this pass**

```
$ wc -l ; md5sum ; stat -c '%y %s' research/CAMPAIGN_STATE.md
first read :  7882 lines  6522bba943d472b9ed7c71a5132962ee  2026-12-10 19:10:47  1249064 B
at snapshot:  7940 lines  f8b5447971e34517cf283078e79a162d  2026-12-10 20:14:42  1259804 B
$ grep -n '^## Heartbeat' research/CAMPAIGN_STATE.md | tail -2
7729:## Heartbeat 2026-12-10 18:49 (+08:00) — Lead round 38 (freshSession)
7886:## Heartbeat 2026-12-10 19:49–20:20 (+08:00) — Lead round 39 (freshSession)
```

### Numbers in this document that I did **not** verify, listed rather than omitted

1. **Every duration** — `1350 s` (`[R149]`), `6 s` (`[CI105]`), `2 s` (`A312`), `1 s` (`S114`, `S115`), and round 37's `190 s` / `5 s`. No archived log records wall clock; all are `[转述]`.
2. **`[F9C38]`'s 208-line run and every `[E]` figure** built on it — `5152`, `10304`, the `176`-word classification, family 18's prefix table, `SELFTEST_PASS=64/64`. The script's md5 **is** verified; the run's is absent.
3. **`[R149]`'s probe** — `688 / 386 / 152 / 0`. `/tmp/r149/probe.py` exists, is not archived, and I did not read it. The two load-bearing values are cross-checked against `[F9C38]` instead.
4. **`[GATE38]`'s selftest, aggregates, flip controls and `SIGMA_MEMORY_RULE_DEMO`** — I ran no tool.
5. **Round 38's own claim that `A310`'s `.olean` existed early enough for `[A312]`'s import** — not re-checked; `A310CutFreeEightTwelveRepair.olean` exists (471,344 B, mtime `18:19`) and `A312`'s log shows no import error, which is as far as a text pass can go.
6. **All `[转述]` from round 39's heartbeat** (`:7886`–`:7940`) — the gating narrative, the `2-slot` wrapper, the `LEAN_PATH` claim, the `EXIT=0`/zero-warning statements, and the `git status -sb` line. I ran no compile and no `git` write; I did not run `git status` at all.
7. **`CaseI96`'s family misattribution (D19)** — `[转述]` from `:7915`; I did not open `CaseI95`/`CaseI96`.
8. **Anything about `n ≠ 8`, `L > 12`, families 16–21, or `N ≥ 11` for the corridor** — no artifact exists, so there is nothing to verify and nothing is claimed.

### Verdict on this document's own gates

- **`Σ` printed?** **Yes, three times, each with its domain in the same cell** — `Σ(5 of 5)` (§0.2, §4.2), `Σ(2 of 5)` at `[L]`-only (§4.3, §4.4), `Σ(6 of 6)` round 37 re-measured (§4.5) — plus a `choice` ledger of **31** printed for the first time, and **refused three times** with the exact strings `Σ REFUSED (unmeasured input)` (§5.2) and `Σ REFUSED (invalid domain)` (§4.6), plus one provenance refusal named separately.
- **`—` cells printed:** **33**, each attributable: `[A313]` **8** (§0.2 — md5/lines/bytes/prints/thm/zero-ax/`choice`/log), `[BP152]` **8** (same eight), `[GATE38]` **4** (prints/thm/zero-ax/`choice`; its md5, lines and bytes are measured and printed), `[F9C38]` **4** (same four), `[D10]` **4** (same four) — **28 in §0.2** — plus the gate table's **4** `release-pass compile` cells in §5.2, plus `[D10]`'s one METRIC PROFILE cell in §2 L10: `28 + 4 + 1 = 33`. Every one is accounted for in §4.6; none is silently filled, and the two absences are `—` **by construction**, not by omission.
- **Unverified numbers:** 8 classes, listed by name above, none omitted.

<!-- footer. A file cannot contain its own digest, so `wc -l` and `wc -c` cover this WHOLE file, the md5 covers it
     MINUS these three comment lines (`head -n -3`), and every field is fixed-width so filling it changes no byte:
     wc -l = 0727   wc -c = 093845   md5sum(head -n -3) = 306c9a377e5fa6eeea07b2f7def6eeed -->
