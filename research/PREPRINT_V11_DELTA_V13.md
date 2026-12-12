# Preprint v11 — Appendix R, delta 13: round 40's eleven rows, the `Σ` that summed a subset, and the `∀` whose premise has no instance

**Lane:** F10, round 41 (paper / release draft), dispatched by round 41's F10 slot. **Owned file:** this one, created. **No other file touched, renamed, edited, compiled, moved or deleted** — no `.lean` written, no `.olean` installed, no `lake build`, no `lean` invoked, no `SingleBlackEarly`/`SingleBlackFull` opened, and `scripts/gate_round40.py` was **run, never edited** (five runs across three read-only modes, disclosed below). **Snapshot of `research/CAMPAIGN_STATE.md`:** `2026-12-10 21:54:03 +08:00`, **8,520 lines / 1,374,930 B / md5 `736cc476593e999c3641c1fabf0e2f94`**. **Round-40 record:** `:8181`–`:8461`. **Round-41 record (as of that snapshot):** `:8463`–`:8520`.

**The record moved while I read it, twice, and the citations are dated because of it.** First measurement in this pass, `21:53:59`: **8,459 lines / 1,366,151 B / md5 `c0ce69318c00299a052cc5a4daa050e1`**. Second, `21:54:03`: **8,520 lines / 1,374,930 B / md5 `736cc476…`** — 61 lines added in four seconds. Third, `22:05`: round 41's first two lane logs appeared in `research/gate-logs-2026-12-10-round41/` (`gate_A320.log` 890 B, `gate_S118.log` 1,126 B) against sources `A320CutFreeEightFourteenPush.lean` (`08ec9687b4b7e8f25665a4448f9b27ce`, 11 printed rows) and `S118LayerTableOrbitAction.lean` (`6f362f6f5659c939dcecb6bfd5fb0e6a`, 15 printed rows, 10 axiom-free). **Every line number below is from the 8,520-line snapshot unless the sentence says otherwise, and round 41's own two rows are outside this document's domain** (§10 item 12).

**What this delta is for, stated first because it is the point of the lane.** Round 40's defects are not theorem defects; every Lean row it gated recompiled byte-identically in round 41. They are **record** defects, and they are three distinct kinds: a `Σ` that summed a subset and read like the archive (§4), an acceptance that turned a kernel implication with a **zero-instance premise** into "pins every counterexample" (§5), and a gate log that was **overwritten in place at the path the record cites**, so that round 40's only `REJECTED` row now survives as a digest inside a sentence (§8.2). Plus one continuation: the Lead's own brief was wrong again, and this time the lane's arithmetic — not the lane's diplomacy — is what settled it (§3).

**Predecessor:** `research/PREPRINT_V11_DELTA_V12.md` — **482 lines, 80,814 B, md5 `021d4f7b6ed895250d33aaa0518fd153`**, re-measured this pass. Its footer claims `head -n -3 | md5sum` = `388c92d5434c51e0ed7817a5879e9ed6`; I recomputed **`388c92d5434c51e0ed7817a5879e9ed6`** — **verified**, fourth consecutive delta whose footer survives an outside check. Its skeleton, scope tags, `LICENSES`/`DOES-NOT-LICENSE` pairing, three-domain `Σ` and `UNTRACED` discipline are carried forward **in shape**; its round-39 content is settled and is not restated here.

**Verbs used:** `wc`, `stat`, `md5sum`, `grep`, `ls`, `find`, `sed`, `awk`, `diff`, `head`, `tail`, `cmp`, `date`, plus **five runs of the round-40 gate tool** (`--all` ×2, `--quiet` ×2 — one piped, one not — and `--selftest` ×1) and one `head -n -3 | md5sum`. Disclosed because they are executions. The tool's own AST audit prints `AST_AUDIT_ALLOWED … subprocess=0 … compile=0 … imports_of_spawn_modules=0` and `AST_AUDIT subprocess=0 os.system=0 eval=0 exec=0 compile=0 other=0`, and `grep -n 'import subprocess' scripts/gate_round40.py` is **empty**, so those five runs started **zero** child processes and compiled nothing; I confirmed that by reading the audit lines *and* the import list, not by trusting either. I did **not** run `scripts/fam_census_round40.py`, I did **not** run `fam_census_round39.py`, and I ran no compiler.

**One measurement discipline I had to enforce on myself, because this record named it.** `echo $?` after a pipe reports the *pipe's* status; `CAMPAIGN_STATE.md:6660` records the round-33 instance of that trap. Every exit code below was measured **without** a pipe (`cmd > file; echo $?`).

---

## 0. Reading guide

### 0.1 Scope tags

Unchanged from delta 12 §0.1 — `[K]` kernel theorem · `[K0]` kernel, axiom-free · `[KD]` kernel whose content is a finite `decide` · `[O]` open `def … : Prop`, never asserted · `[E]` external computation outside the kernel · `[P]` **provenance not resolvable** · `[N]` no artifact · `[R]` rejected at the gate · `[M]` missing — **two added this round, because round 40 produced two new failure modes**:

* `[W]` — **the cited bytes were overwritten in place** at the cited path. Not a stale digest (`[P]`): the path still exists, it holds different bytes, and the record's citation now resolves to the wrong content. `gate_A314.log` is `[W]`.
* `[U]` — **UNTRACED**: a number I could not tie to a line or byte I read. Counted in §10, never quietly dropped.

Provenance of a log: `[L]` = Lead compile of the accepted bytes, attested by a `# LEAD-GATE <module> <iso-time> <command>` header **inside** the log plus an `EXIT=0 wall=<n>s` second line. That header is round 40's process fix and **all six round-40 Lean logs carry it** (`gate_CaseI110.log:1`, `gate_CaseI109Family18Q8LinearExcessStep.log:1`, `gate_S117TraceConcatDecomposition.log:1`, `gate_Round151.log:1`, `gate_A318.log:1`, `gate_BP154.log:1`). Round 41's eight re-gate logs carry **no header and no `EXIT=` line at all** — they are bare axiom blocks — so their `EXIT=0` is `[L]` on `research/gate-logs-2026-12-10-round41/LEAD_RECHECK.md`'s table alone, one notch weaker, and stated rather than glossed.

**A `def : Prop` is never a theorem here**, and round 40 changed the rule's enforcement without changing its content: nullary + `OPEN`/`obligation` docstring ⇒ `DECLARED_OBLIGATION`, never degrades; parameterised ⇒ `PREDICATE`, not an obligation; an obligation appearing in a theorem's **statement** ⇒ defect path. I tested that last clause against the repaired `A314` this pass and it fires (§7 PC-3).

### 0.2 Citation key — eleven rows: eight Lean modules, two evidence/tool artifacts, one paper

Every cell 实测 this pass from module bytes and log bytes.

| key | lane | module / artifact | md5 | lines | bytes | prints | zero-ax **thm** | `choice` | log | prov |
| :--- | :-: | :--- | :--- | ---: | ---: | -: | -: | -: | :--- | :-: |
| `[CI110]` | P5 | `persist-d/CaseI110Family18Q8LinearExcessClosed` | `cdb6eb919ff10a9f3cd04e3bc626f52a` | 463 | 19,147 | **37** | **5** | **0** | `round40/gate_CaseI110.log` + r41 | `[L]`×2 |
| `[GATE40]` | F8 | `scripts/gate_round40.py` + `GATE_TOOL_ROUND40.md` | `3b83e06a2aa818b10077ac593a90ee52` / `51af48b3f4de98f11b58082c81b7d089` | 2,961 / 461 | 139,842 / 28,604 | — | — | — | run by me, 5× | `[E]` |
| `[CI109]` | P4 | `persist-d/CaseI109Family18Q8LinearExcessStep` | `33788f72f0ff7bcfd9a3ac91b3063f93` | 200 | 9,747 | **8** | **4** | **2** | `round40/gate_CaseI109…Step.log` + r41 | `[L]`×2 |
| `[S117]` | P6 | `persist-b/S117TraceConcatDecomposition` | `de59213bceb73a2f4b7168ff36936382` | 194 | 8,329 | **11** | **0** | **0** | `round40/gate_S117…Decomposition.log` + r41 | `[L]`×2 |
| `[R151]` | P3 | `persist-c/Round151CorridorElevenStepLaw` | `7d4ee5d677f0edc09a5bce8b3d539410` | 387 | 19,045 | **15** | **1** | **4** | `round40/gate_Round151.log` + r41 | `[L]`×2 |
| `[A318]` | P2 | `persist-a-width/A318CutFreeTenCollapseRange` | `3eaa010183a9144d4d5099ce535e71a7` | 353 | 18,423 | **19** | **2** | **0** | `round40/gate_A318.log` + r41 | `[L]`×2 |
| `[BP154]` | P7 | `persist-bprime/BP154BallotFirstPassage` | `e62ceb044d6d26f11b10926306d00901` | 411 | 17,400 | **14** | **0** | **0** | `round40/gate_BP154.log` + r41 | `[L]`×2 |
| `[F9R40]` | F9 | `scripts/fam_census_round40.py` + `F9_ROUND40.md` | `4a3157f5b6491c7804fb472885241574` / `7499c998416188fcc82e21f4d8c46915` | 1,999 / 575 | 85,942 / 28,500 | — | — | — | **not run by me** | `[E]` |
| `[D12]` | F10 | `research/PREPRINT_V11_DELTA_V12.md` | `021d4f7b6ed895250d33aaa0518fd153` | 482 | 80,814 | — | — | — | footer **verified** | paper |
| `[A317]` | P1/other | `persist-a-width/A317CutFreeEightThirteenSymbolic` | `af6c36f75e6aee55c2d30c9ece426fed` | 271 | 12,996 | **13** | **0** | **0** | `round39/gate_A317.log` (= r41) | `[L]`×1 |
| `[A314R]` | P1 repair | `persist-a-width/A314CutFreeEightThirteen` | `36dc2a953dd67deea17a5e137518e57f` | 428 | 20,178 | **26** | **7** | **12** | `round39/gate_A314.log` (**`[W]`**) + r41 | `[W]`/`[L]` |
| **Σ(6 round-40 Lean)** | — | `[CI110]+[CI109]+[S117]+[R151]+[A318]+[BP154]` | — | **2,008** | **92,091** | **104** | **12** | **6** | 6 of 6 | all `[L]` |
| **Σ(2 extra rows)** | — | `[A317]` + `[A314R]` | — | **699** | **33,174** | **39** | **7** | **12** | 2 of 2 | `[L]`/`[W]` |
| **Σ(8 Lean rows, both domains)** | — | the eight Lean modules above | — | **2,707** | **125,265** | **143** | **19** | **18** | 8 of 8 | — |

Arithmetic, printed so it can be checked without the cells: lines `463+200+194+387+353+411 = 2,008`; bytes `19,147+9,747+8,329+19,045+18,423+17,400 = 92,091`; prints `37+8+11+15+19+14 = 104`; axiom-free theorems `5+4+0+1+2+0 = 12`; `choice` rows `0+2+0+4+0+0 = 6`. The two extra rows: `271+428 = 699`, `12,996+20,178 = 33,174`, `13+26 = 39`, `0+7 = 7`, `0+12 = 12`. Sums: `2,008+699 = 2,707`; `92,091+33,174 = 125,265`; `104+39 = 143`; `12+7 = 19`; `6+12 = 18`.

**Three domains, three denominators, and the reason there are three.** Round 40 dispatched **10** lanes (`:8211`) and gated **9** rows; `[A317]` and `[A314R]` are **not** among those nine (`:8399` lists the nine by name and neither appears), so they are a separate domain and are never added to the 104. The second domain is not decoration: `[A314R]` is the only module in this document that carries `choice` in double digits, and adding it to the round-40 numerator would move `Σ(6)`'s `choice` from 6 to 18, a factor of three, on no mathematics.

**`143` is not a quality number and must never be quoted without its domain.** It is dominated by three Front-D/A tables (`37 + 26 + 19 = 82`), whose rows are per-clause witnesses and per-definition `rfl`s, i.e. instances, not theorems about all `t`.

### 0.3 Three things this brief says that the disk contradicts, and one it says that the disk confirms

1. **"`A317` … 来自另一线程 `e471e7a2…`，不计入 round-40 ledger"** — **the exclusion is right and the attribution is not resolvable.** The record says it twice: `:8420` ("dispatched from thread `e471e7a2…`, **not** round 39's `abaeac27…`; it is not one of the 14 lanes in this round's ledger") and `:8399` (round 40's tally of nine, `A317` absent). But round 40's **own dispatch table lists `A317CutFreeEightThirteenSymbolic.lean` as lane P1** (`:8218`), and there is exactly **one** such file on disk (`af6c36f7…`, 271 lines). So the same bytes carry two provenance claims — round-40 P1, and another thread — and the record never says which wrote which lines. The *file* is `[L]`-gated; its *authorship* is `[U]` (§10 item 2, §8.3).
2. **"round-40 的 9 个 gated 行"** — **exact**, and I re-derived the nine from `:8399`: `F10`, `CaseI110`, `F8`, `CaseI109`, `S117`, `Round151`, `A318`, `BP154`, `F9` = 9. What the record does **not** say in one sentence is that round 40 dispatched 10 (`:8211`) and its dispatch table's P1 is `A317` (`:8218`), so `9 + 1 = 10` closes only if a reader performs the addition the campaign's own additive-ledger rule (`:8040`) was written to force (§2.2).
3. **`F8` is `PASS`** — **true at 21:23 and no longer reproducible at 21:56, with the tool's bytes unchanged.** `scripts/gate_round40.py` is still `3b83e06a2aa818b10077ac593a90ee52 / 2,961 lines / 139,842 B`, and `--selftest` now returns **`SELFTEST_PASS=74/82`, `positive=45/52`, `negative=29/30`, `SELFTEST=FAIL`, exit 1**. The **8** failing controls are exactly the eight that measure `gate_A314.log` and `A314`'s verdict (§8.2), and the log they measure was overwritten at `21:27:49`. **The tool did not break; its inputs moved**, and the record pinned the tool and not the inputs.
4. **Daytona "no new data"** — **confirmed and re-measured**: `research/daytona-2026-12-08/` has **12** entries, newest `SUMMARY.md` at `2026-12-09 23:01:51.396 +0800` (35,440 B), and `find research/daytona-2026-12-08 -newermt '2026-12-09 23:01:52'` returns **empty** — bit-for-bit the state delta 12 measured (§7).

---

## 1. The round-40 delta: eleven rows, each with its pair

### L1 `[CI110]` — the q = 8 obligation's right-hand side is now a closed form, and it is **one greater than the cap** at every `t` (463 ls · `cdb6eb919ff10` · `[L]` 3 s)

**PROVED (`[K]`, 5 axiom-free, `choice` **0**).** `excess110 t := 28t − 4 + 2⌊(t−1)/2⌋` (`:146`), `cap110 t := 28t − 3 + m110 t` (`:112`) with `m110 t := 2⌊(t−1)/2⌋ − 2` (`:111`) — the same potential `CaseI105` uses. Then
`excess110_eq_cap_plus_one : excess110 t = cap110 t + 1` (`:151`), **symbolically for every `t`**, closed by `unfold` + `omega`; `excess110_linear_bound : excess110 t ≤ 29 * t` for `t ≥ 4` (`:157`), i.e. `K = 29, C = 0`; `ci110_closed_form_identity` (`:163`) packages both. Six **verbatim band-1 mirrors** `ci110_{E_b1_r1, E_b1_r8, N_b1_A, N_b1_eq, W_b1_r8, S_b1_r8}_uniform` at `:193, :210, :227, :244, :257, :274`, and **18** inhabited witnesses at `t ∈ {4,5,6}` (`:299`–`:371`, six clauses × three `t`), each `⟨L, by decide⟩`.

**Two byte-level agreements I checked, because the record's claim is about *identity* and identity is checkable.** (i) The obligation body at `:414`–`:421` is **byte-identical** to `CaseI109…:180`–`:187` (I diffed them: the only differing line is the declared name). (ii) Both are byte-identical to `CaseI105Family18Q8ClauseTable.lean:1074`–`:1081`, the settled q = 8 obligation, down to `28 * t - 4 + 2 * ((t - 1) / 2) ≤ H` and the six hypotheses. So the Best-of-N pair did not weaken, strengthen or re-spell the target. **That is fidelity to a source, not independence between the pair** — and the distinction matters for what the pair "bought" (§1 L3).

**LICENSES** — (i) **the closed form of the obligation's own right-hand side**, symbolically, for all `t`; (ii) the **`cap + 1` gap as a named, checkable fact**: `cap105 4 = 109` and `excess110 4 = 110`, `cap105 5 = 139` and `excess110 5 = 140` (the record's own arithmetic at `:8280`, which I re-derived from `:112`/`:146` — `28·4−3+(2·1−2) = 109`, `28·4−4+2·1 = 110`); (iii) six uniform mirrors with the potential in scope; (iv) 18 inhabited clause instances; (v) `ci110_witness_agreement` (`:401`), **axiom-free**, tying 15 kernel equalities to the landed `ci106_*_uniform` offsets.

**DOES NOT LICENSE** — **the implication**, and this is the whole of what is missing: no one has shown that every `ConsistentWord` of drift `(9t−1, −(10t−1))` forces `H ≥ excess110 t`. `caseI110_q8_full_linear_excess_open` (`:414`) is a nullary `def : Prop` whose docstring opens `/-! ## 9. OPEN:` (`:408`) and carries the file's own ban in Chinese — `族 18 未证明，禁止计入族账` — so it is `DECLARED_OBLIGATION`, never asserted, never in the axiom block (37 printed rows = 37 theorems; the file declares 13 `def`s none of which is printed). Also not licensed: family 18 in the ledger; bands 2/3; the clause table's **truth** (mechanical extrapolation, not BFS); `cap110` as a theorem (it is BFS-derived evidence); and — the sentence round 39 already had to walk back — **not** "`omega` inherits `choice`". This file has **`choice` = 0** with 32 `omega`-closed rows.

**AXIOM PROFILE** — `[]` **5** · `[propext, Quot.sound]` **32** · `choice` **0** · `sorryAx` **0** · 37 rows, `5+32 = 37`; **zero `def : Prop` rows printed**. Histogram measured from `gate_CaseI110.log`, and independently reproduced in `round41/r41_CaseI110Family18Q8LinearExcessClosed.lean.log` (same 37/5/0).

### L2 `[GATE40]` — the audit tool `PASS`, and the first tool in this campaign whose **self-test could be invalidated by an archive edit** (2,961 ls · `3b83e06a2aa8` · `[E]`)

`scripts/gate_round40.py` (2,961 lines, 139,842 B, md5 `3b83e06a2aa818b10077ac593a90ee52`) and `research/GATE_TOOL_ROUND40.md` (461 lines, 28,604 B, md5 `51af48b3f4de98f11b58082c81b7d089`). Predecessor pin re-measured live: `PREDECESSOR tool=scripts/gate_round39.py md5=6bd9458866e93e47168cbdd1991c5e68 lines=1995 bytes=90426 PIN=yes (hashed, never imported and never executed)`.

**What I ran and what came back, all four modes, no pipes.**

```
$ python3 scripts/gate_round40.py --selftest   ; echo $?   → 74/82, SELFTEST=FAIL, 1
   SELFTEST_PASS=74/82   positive=45/52   negative=29/30   SKIPPED=0   P_NE_N=yes
   SELFTEST_THREE_CLASS=… covered_by_controls=NO
   SELFTEST_FAILURES=[8 names — all of them A314 rejection measurements, see §8.2]
$ python3 scripts/gate_round40.py --all        ; echo $?   → 304 rows, GATE_VERDICT=PARTIAL_PRESENT, 1
   AGGREGATE_PARTITION all_pass=2 partial=1 rejected=0 failed=0 missing=0
   REGRESSION_EXPECT_OK=2/3   (A314 pinned=REJECTED_BY_MEMORY measured=PASS_PARTIAL match=NO)
   SIGMA included=3 excluded=0 unmeasured=0
   SIGMA_TOTALS printed=304 … zero-axiom-rows=15 AXIOM-FREE-THEOREMS=15 choice-rows=27
$ python3 scripts/gate_round40.py --all        → byte-identical to the run above (`cmp` empty)
$ python3 scripts/gate_round40.py --quiet      ; echo $?   → PROP3_SIGMA + SIGMA_TOTALS only, 1
```

**The three-class arbitration is implemented and it moves verdicts on unchanged bytes**, which is the part worth carrying: `Round149` `1 declared / 0 degrade` → `PASS` (round 39: `PASS_PARTIAL`), `CaseI105` `3 declared + 1 predicate` → `PASS` (round 39: `PASS_PARTIAL`, four names). The control that encodes the old behaviour (`pos_round39_false_positive_vs_round40_degrade` → `4/0`) still passes **today**, i.e. the split is reproducible even though the archive moved.

**LICENSES** — a working three-class `def : Prop` ruler with both directions pinned; a **kernel-OOM axis separate from the error count** (`MEMCAP_AUDIT … kernel_oom_markers=22 error_lines=25 plain_error_lines=3`, and `MEMCAP_SUM 22+3+0=25` partitioning with nothing double-counted); a `le_rfl` detector that runs on de-commented text and cannot be fooled by a docstring (`neg_le_rfl_in_a_docstring_is_not_code`) or a longer identifier (`neg_le_rfl_in_a_longer_name_is_not_a_hit`); and a `def`-row axis that refuses to count a printed `def` as an axiom-free theorem.

**DOES NOT LICENSE** — any mathematics; any "the lane proved it" reading; **and not its own 82/82**. The tool is a measurement of an archive, and its selftest is a measurement of *six* named live inputs (`INPUT_SNAPSHOT_MD5` is printed: `dde68f959eb5ae402e8fc4f83b9cfd32` at 21:56, `3fb8a2b52a68fc98a437aaacf6e16e9a` in the tool's own §6 block). Two archived documents now disagree with the tool running today — `GATE_TOOL_ROUND40.md` §4 (`SELFTEST_PASS=82/82`, `SELFTEST=OK`, `covered_by_controls=yes`) and §6 (`REJECTED_PRESENT`, `printed=278`, `choice-rows=15`) — and **neither disagreement is a tool defect**: §8.2 identifies the single file whose overwrite produces all three. **The reusable rule: a gate tool must pin the md5 of every input it measures, not only of its own predecessor.**

### L3 `[CI109]` — the step/induction lane proves the one-step law and the `t = 4` base and **stops at a named wall** (200 ls · `33788f72f0ff` · `[L]` 71 s)

**PROVED (`[K]`, 4 axiom-free, `choice` 2).** `excess109 t s := s.1` (`:99`); the one-step law `ci109_excess_succ` (`:108`); the increment bound `|Δexcess| ≤ 10t − 1` (`:128`, carries `choice`); `ci109_cap105_t4 : cap105 4 = 109` (`:140`, axiom-free `decide`); `ci109_base_excess_t4 : excess109 4 (cap105 4, .east) = 109` (`:143`, axiom-free); an inhabited band-0 witness at `(t, L) = (4, 1)` inside `clauseW_b0_A` (`:149`), packaged at `:155`. Two nullary obligations, `ci109_step_closure_open_obligation` (`:168`) and `ci109_q8_full_linear_excess_open_obligation` (`:180`), both docstring-`OPEN`, both `DECLARED_OBLIGATION`, **neither asserted**: `grep -nE ': *(ci109_step_closure_open_obligation|ci109_q8_full_linear_excess_open_obligation)'` returns **0** (four hits total, all comment mentions at `:11`, `:49`, `:58`, and the two definitions).

**The Best-of-N result, scored without charity.** Both lanes hit the same wall from opposite sides. `[CI109]` (step/induction) proves the law and the base and cannot assemble the conclusion, because the assembly needs `pred105`'s closure across bands 0–3 and **bands 2/3 do not exist anywhere in `CaseI105`** — it named that as the first open obligation. `[CI110]` (closed form + profile counting) proves the obligation's right-hand side and its `cap + 1` identity with the implication untouched. **Neither closes it.** What the pair bought is a de-duplicated obstruction: one opaque phrase ("q8 linear excess", seven rounds in the ledger) became **two named links** — a missing bands-2/3 clause table and a `pred105`/`phi105` step closure.

**LICENSES** — the one-step law; the increment bound; `cap105 4 = 109` as a **kernel numeral** (the same number now has three paths: this `decide`, `[CI110]`'s `rfl`-level arithmetic, and the Lead's hand computation `28·4−3+(2·1−2)`); the `(4,1)` witness; and the *statement* that the q = 8 obligation is a verbatim mirror of `CaseI105:1074`–`:1081`.

**DOES NOT LICENSE** — the closure, the excess bound, family 18 in the ledger, any claim that the blocker is **one** link, and any `choice`-vs-`omega` inference: the 2 `choice` rows here are `ci109_lam_bounded` and `ci109_excess_increment_bound`, inherited from `obtain` over `m105_even`'s `∃`, with `m105_even` **kept** in context (never `clear`ed) — which is a fact about this proof, not about the `Int` domain.

**AXIOM PROFILE** — `[]` **4** · `[propext, Quot.sound]` **2** · `[propext, Classical.choice, Quot.sound]` **2** · `sorryAx` **0** · 8 rows, `4+2+2 = 8`; 8 theorems, all printed; 3 `def`s, none printed.

### L4 `[S117]` — the trajectory splits at `m + n`, and the **preimage form** is the new row (194 ls · `de59213bceb7` · `[L]` 1 s)

**PROVED (`[K]`, 0 axiom-free — honestly zero, `choice` 0).** `s117_trace_split` (`:60`), `s117_drift_split` (`:68`), `s117_heading_split_dirOf` (`:77`) — **restatements** of `S104TraceDriftConcatSplit.lean:353`, `:412`, `:397`, which the record's brief wrongly said S104 had proved "only for the abstract algebra". Then the row that is not a restatement: `s117_reach_iff_fibre` (`:120`) —

```
wordTrace w (m + n) = (p, d)  ↔  ∃ p₁ d₁ p₂ d₂,
    wordTrace w m = (p₁, d₁) ∧ wordTrace (s104_shift w m) n = (p₂, d₂) ∧
    p = addPoint p₁ (s104_rotPoint (m + 2 * s104_countTrue w m) p₂) ∧
    d = s104_rotDir   (m + 2 * s104_countTrue w m) d₂
```

— an exact `↔` with the rotation exponent **computed from the prefix** (`m + 2·countTrue w m`), inhabited at `(m, n, w) = (2, 2, maskWord 0b1010)` with both sides `decide`-equal to `((2,2), .north)` (`:164`, `:168`, `:173`). `s117_trace_is_join` (`:99`) and `s117_reach_iff_join` (`:107`) are the join-form; `:120` is the fibre-product form.

**LICENSES** — the four-variable preimage characterisation of the split, which is the shape a search decomposition needs; an inhabited witness with numerals; and **zero `def : Prop`** in the file (`grep -cE '^\s*def [a-zA-Z0-9_]+ : Prop'` = **0**), so nothing here can be an unadvertised obligation.

**DOES NOT LICENSE** — any MITM algorithm, any half-exponent or `2^24` claim, any compact representation of the half-word fibre (the file says the `↔` does not claim one, and that is the real gap); a `Word (m+n)` type (words are `Nat → Bool`, so the `↔` is pointwise — the only faithful form); and **the novelty of items (1)/(2)**. The brief was wrong about S104; the lane corrected it and said so.

**AXIOM PROFILE** — `[propext, Quot.sound]` **6** · `[propext]` **5** · `[]` **0** · `choice` **0** · `sorryAx` **0** · 11 rows, `6+5 = 11`. **Zero axiom-free rows is the honest outcome for a composition-plus-one-`decide` file** and the record reports it rather than padding it; the same is true of `[BP154]`.

### L5 `[R151]` — five counters move by 0 or `+1` per step, **for every state**, and the N = 11 obstruction loses one disjunct (387 ls · `7d4ee5d677f0` · `[L]` 1 s)

**PROVED (`[K]`, 1 axiom-free theorem, `choice` 4 all inherited).** For **every** `State` and **every** horizon:
`r151_rank_step` (`:143`), `r151_EupTo_step` (`:149`), `r151_VupTo_step` (`:160`), `r151_revisitCount_step` (`:174`), `r151_undMult_step` (`:207`) — each of the form `f (N+1) = f N ∨ f (N+1) = f N + 1`; the supporting `r151_mult_succ` (`:190`), a one-step list law for the undirected multiplicity re-derived from Round 128's `mult_succ`. Then the reduction: `r151_N11_step_obstruction_eq_firstEdge` (`:249`),

```
Round150.r150_N11_step_obstruction_open ↔
  (∀ s, rUsedUpTo s 10 = 1 → revisitCount s 10 = 1 → firstEdgeAt s 10 = true)
```

proved **both directions** — `rcases h with hfe | hfr` then `freshLand_imp_firstEdgeAt s hfr` — so the disjunct `freshLand s 10 = true` is **redundant in form**, and `:262` re-states the same fact as propositional equality (`propext`, the file's only `{propext}`-only row besides `r151_EupTo_step`). The master conjunction `r151_corridor_eleven_step_law_master` (`:323`) bundles all of it. Honest status of `undMult ≤ 2` kept: rank-0 slice unconditional (`:271`), `revisitCount ≤ 1 → undMult ≤ 2` (`:277`), the reduction from the unicyclic-revisit statement (`:290`), and the unconditional rank-1 envelope left as a bare `Prop` (`:134`).

**The witness, and what it does and does not inhabit.** `r151_tbBoard_N10_N11_witness` (`:304`, **axiom-free**, one `decide`): `tbBoard` at `N = 10` is `(V,E,rUsedTo,rev) = (9,9,1,1)` and at `N = 11` `(10,10,1,1)`, and step 10 is **both** `firstEdgeAt = true` **and** `freshLand = true`. So it realises the `+1` branch of `VupTo`/`EupTo` and the `=` branch of `revisitCount`/`rUsedUpTo`, **and it inhabits the hypothesis of the reduced obstruction** (`r(10)=1 ∧ rev(10)=1`) whose conclusion it satisfies. It is **not** an instance of Round 150's confinement: `rev(11) = 1`, and that theorem's premise wants `≥ 2` — which is the vacuity in §5 arriving from the other side.

**LICENSES** — (i) the five `0-or-+1` laws, quantified over **all** states and horizons, with no premise and therefore not vacuously true in the `∀→` sense; (ii) the both-directions equivalence, which is a genuine **simplification** of an open statement (one disjunct removed, nothing proved); (iii) the unconditional rank-0 and revisit-≤1 slices; (iv) the fixed-board witness; (v) the master conjunction. **This is the row I choose for §12.**

**DOES NOT LICENSE** — N = 11 closure (the reduced statement is *equivalent* to Round 150's, so it is exactly as open); the unconditional rank-1 envelope; `undMult ≤ 2` from `rUsedUpTo ≤ 1` alone; global finiteness of `rUsedUpTo` or `undMult` (known false); anything at `N ≥ 12`; and any highway/density claim.

**AXIOM PROFILE** — `[]` **3 rows** (= **1** axiom-free *theorem* `r151_tbBoard_N10_N11_witness` + **2** printed `def : Prop` rows) · `[propext]` **2** · `[propext, Quot.sound]` **6** · `[propext, Classical.choice, Quot.sound]` **4** (`:271`, `:277`, `:290`, `:323`, all inherited from Round-136/82/150 re-exports) · `sorryAx` **0** · 15 rows, `3+2+6+4 = 15`.

**Two ruler notes, because both numbers in this row have been quoted with the wrong one.** (a) "axiom-free (1)" and "3 rows" are both right: 1 theorem + 2 printed nullary `def`s, and the standing rule is that a `def : Prop` is **never** printed — this lane printed its two deliberately ("for transparency"), which is the opposite of smuggling but contaminates any `grep | wc -l`. (b) The file's header (`:81`–`:82`) says "the only `decide` leaves are the two closed-term non-vacuity [checks]"; I measure **8** `decide` occurrences, of which **one** is a `decide` *tactic* (`:310`, the fixed-board witness) and three are `decide` *propositions* inside `r151_mult_succ`'s `change` (`:192`–`:195`). No `decide` block enumerates configurations, which is the claim that matters.

### L6 `[A318]` — the width-10 collapse is a **range** theorem with a **proved** threshold, and the census ladder it reports is **A315's ladder transported** (353 ls · `3eaa010183a9` · `[L]` 2 s)

**PROVED (`[K]`, 2 axiom-free, `choice` 0).** The general lemma `a318_prefixMatchedDec_width_k_false_of_L_lt_2k : L < 2k → a296_prefixMatchedDec k w = false` (`:83`) — the "`L < 2k` ⇒ width `k` dead" fact, **with no hypothesis about parity**, which is what makes the range theorem cheap. Then `a318_cutFreeBelowDec_10_eq_5_range : ∀ L, L ≤ 11 → ∀ w : a296_Word L, dec10 w = dec5 w` (`:109`), its census corollary `|cutFree 10 L| = |cutFree 5 L|` for `L ≤ 11` (`:128`), the threshold pinned from **both** sides — `a318_width6_not_live_below_12` (`:98`) and `a318_width6_live_at_12` (`:141`, axiom-free witness `111111000000`) — the joint form (`:158`), the second collapse `dec10 = dec8` for `L ≤ 15` (`:170`, `:183`), symbolic doubling past the width-8 gate (`:234`, `:258`), the census `1376, 2576, 5152, 10304, 20608` at `L = 11..15` (`:266`–`:286`), and `a318_width6_deficit_176` (`:295`).

**The brief was wrong here and the lane was right** — the sequel to round 30's `A297` (§3). One bare `def : Prop` (`:308`, `a318_cutFree10_L16_first_cell`, docstring `OPEN — never asserted`, never printed) remains, and it is the only thing in the file that is not a theorem.

**The claim I cannot let stand, and it is the record's, not the lane's.** `CAMPAIGN_STATE.md:8357` says the first four census values are "`a315_census 11…14`, from a recurrence in **a file this lane never imported**" and concludes "**Two independent modules, one ladder**". `A318CutFreeTenCollapseRange.lean:1` is **`import A315CutFreeTransferRecurrence`**, and the file's proofs use five A315 names: `a315_census_11/12/13/14` at `:268/:273/:278/:283` and `a315_doubling_ge12` at `:290`. All five values are `rw [a318_cutFreeList_10_eq_8_range …]` followed by `simpa [a315_census] using a315_census_<L>` — i.e. **transports of A315's numerals through A318's collapse**. That is a legitimate and useful theorem; it is **not** a second module's independent census. The genuine independence in play is **F9's three code-disjoint routes**, not A318's. (§9 PC-1.)

**LICENSES** — the range theorem on `L ≤ 11` with its hypothesis discharged rather than assumed; **both** sides of the width-6 threshold at `L = 12 = 2·6`; the width-8 collapse to `L = 15`; the doubling law for `L ≥ 16`; and, as a transport, the value of `|cutFree 10 L|` at `L = 11..15` **given** A315's.

**DOES NOT LICENSE** — `|cutFree 10 16| = 39340` (`:308` is a bare `Prop`, and its own docstring says the `2^16` enumeration is out of reach under the ≤ 8-word `decide` budget); any enumerated value for `L > 15` (values beyond are the doubling law's output); any `n ∉ {5,8,10}`; any transfer matrix; any `C < 2` density law; any trajectory or SFT reading of the prefix windows; **and not "two independent modules, one ladder"** (§9 PC-1).

**AXIOM PROFILE** — `[]` **2** (`a318_width6_live_at_12`, `a318_collapse_fails_at_12` — both single-word `decide`) · `[propext, Quot.sound]` **17** · `choice` **0** · `sorryAx` **0** · 19 rows, `2+17 = 19`; 19 theorems, all printed, and the one `def : Prop` **not** printed.

### L7 `[BP154]` — `BP153`'s missing item 2 is closed as a proved finite-`N` **first-passage recurrence** (411 ls · `e62ceb044d6d` · `[L]` 2 s)

**PROVED (`[K]`, 0 axiom-free, `choice` 0).** `bp154_prefixFirstPassage n k` (`:118`) counts length-`n` words whose walk `bp143_Q` **first** reaches `+k` at step `n`, via `bp154_firstReach` (`:112`) — `decide (Q w n = k) && (List.range n).all (fun j => decide (Q w j < k))`, i.e. first passage by construction and not by a final-position count. Then

```
theorem bp154_prefixFirstPassage_succ (n k : Nat) :
    bp154_prefixFirstPassage (n + 1) (k + 1)
      = bp154_prefixFirstPassage n k + bp154_prefixFirstPassage n (k + 2)   -- :289
```

from the two first-bit shifts `bp154_firstReach_false_iff` (`:167`) / `bp154_firstReach_true_iff` (`:223`); containment `F n k ≤ bp148_voltageFiber n k` (`:342`); and the sharpest honest necessity gate `F n k > 0 → k ≤ n ∧ n % 2 = k % 2` (`:357`, from `bp144_Q_eq_popcount` + `bp144_Q_parity`). Three witness numerals proved by `decide`: `F(3,1) = 1` (`:381`), `F(4,2) = 2` (`:384`), `F(5,3) = 3` (`:387`), plus `voltageFiber 4 2 = 4` (`:390`).

**Why the recurrence is not a tautology, checked from the definition rather than from the file.** `F(3,3) = 1` (all three bits `+1`, and `Q` is strictly below 3 before step 3), so `F(4,2) = F(3,1) + F(3,3) = 1 + 1 = 2` ✓; `F(4,4) = 1`, so `F(5,3) = F(4,2) + F(4,4) = 2 + 1 = 3` ✓. The three numerals the file proves are forced by the recurrence and the recurrence is forced by first-passage; nothing is fitted.

**LICENSES** — an **exact finite-`N`** first-passage counting law on the linear re-encoding; the containment of the first-passage sub-fibre in the final-position fibre; the parity/bound gate; and the three numerals.

**DOES NOT LICENSE** — the reflection identity `n·F n k = k·fiber n k` (the file explicitly declines it, and the brief allowed the recurrence route instead); any ballot quotient; any `o(N)` or sublinear-density bound; any midpoint word; any highway or period statement; **any revival of B′**, which stays retired — an exact finite counting law about a linear re-encoding is the only kind of row that front can produce, and `p = (N−q)/2` (not `(N+q)/2`) is the index it uses.

**AXIOM PROFILE** — `[propext, Quot.sound]` **9** · `[propext]` **5** · `[]` **0** · `choice` **0** · `sorryAx` **0** · 14 rows, `9+5 = 14`; zero `def : Prop`. **The record says "`Quot.sound` on 10"; I measure 9 of 14** (§9 PC-5).

### L8 `[F9R40]` — the external adjudication that corroborated a kernel theorem and **found the vacuity the Lead missed** (1,999 + 575 · `4a3157f5b649` / `7499c9984162` · `[E]`)

`scripts/fam_census_round40.py` (1,999 lines, 85,942 B, md5 `4a3157f5b6491c7804fb472885241574`) and `research/F9_ROUND40.md` (575 lines, 28,500 B, md5 `7499c998416188fcc82e21f4d8c46915`). **I did not run it** — it enumerates `2^16` words and I am not the lane for an expensive re-computation — so every number in this row is `[转述]` from the report's own lines, except the hashes, which I measured.

**Its own self-digest verifies, which is rare and worth recording:** `head -n 574 research/F9_ROUND40.md | md5sum` = **`d4424195dd7159b2662dcc5e921f9e31`**, exactly the `SELF_HASH` the file prints at `:575`. Second external confirmation of a lane's self-hash this round (the first is `[D12]`'s footer).

**What it establishes, per its own table (`:170`–`:186`).** Three code-disjoint routes — A: enumerate all `2^L` words and evaluate the four literal `MatchAt` equations; B: a segment/deviation DP that never builds a word; C: a closed form with inclusion–exclusion — agree **point by point** on `n ∈ {5, 8, 10}`, giving `|cutFree 8 13| = 5152`, `|cutFree 8 14| = 10304`, `|cutFree 10 16| = 39340`. The `A315` recurrence is **parsed from source text** (`base = 1, coef = 2, corrections {(3,4),(7,20),(11,176)}, else 0`) and reproduces every census point `L = 0..14` with `DISAGREEMENT_COUNT=0`. The clause law `band-0 = 2q+2 / band-1 = 4q+4` holds at **q = 7, 8, 9, 10** and is **`UNDECIDED` at q = 11** (`CaseI107` is a 12-clause band-1 *prefix*, not a table).

**What it establishes about the record, which is the part I cite in §5.** `R150_CONFINE=MATCH` (`F9_ROUND40.md:324`–`:339`, `CAMPAIGN_STATE.md:8447`–`:8449`): the N = 11 confinement's antecedent has **0** realizable instances, **1216** instances over all colour sequences with **1088** conclusion violations, and a non-vacuous step-law slice of **128** instances with **0** violations.

**LICENSES** — corroboration of a kernel theorem by three routes sharing no code; the q-law as **four** datapoints and an explicit `UNDECIDED` at the fifth; the vacuity measurement that amends the Lead's own acceptance; and a **retraction of its own predecessor**: `F9_ROUND38.md` §3.3's maximum-revisit column is a *label* error — `5, 6, 7, 8` over the whole `rofL ≤ 1` set at `N = 9..12`, `1` only over the *realizable* subset — and the column is marked superseded while the round-38 verdict stands because its numbers reproduced.

**DOES NOT LICENSE** — any theorem; any upgrade of `39340` from measurement to theorem (the bare `Prop` is still its only Lean statement); any `q ≥ 12` claim; any reading of `FAM18_TMIN = 5` other than `EXTRAPOLATION` (the **published slice's** measured `TMIN` is **3**, and no published clause witnesses 5); any statement about a *different* transport than `a296_toBlock = (r,r,r,r)`.

**Its own controls** — `AXES 23/23 MATCH`, `ASSERTIONS=32/32 (positive 27/27, negative 5/5)`, `CAUGHT=16/16`, `SELFTEST_PASS=32/32` — are `[转述]` from `F9_ROUND40.md:60`–`:66` and `:430`–`:461`. I did not re-run them and I do not add them to any `Σ`.

### L9 `[D12]` — the round-39 delta, whose only job here is to have its footer survive a stranger (482 ls · `021d4f7b6ed8` · paper)

`research/PREPRINT_V11_DELTA_V12.md`, 482 lines / 80,814 B / md5 `021d4f7b6ed895250d33aaa0518fd153`; `head -n -3 | md5sum` = **`388c92d5434c51e0ed7817a5879e9ed6`**, matching its own footer. Twelve `LICENSES`/`DOES-NOT-LICENSE` pairs, one `REJECTED` row, one integrity retraction, seven prose corrections. Accepted as **`PASS`-as-paper** at `:8238`–`:8252`, with all seven of its findings re-verified by the Lead against the artefacts.

**LICENSES** — the twelve pairs; the three-domain `Σ` (`Σ(8) = 420/40/28`, `Σ(2 carried) = 278/8/15`, `Σ(10 of 10) = 698/48/43`) as a *demonstration* of the rule that a `Σ` may only contain rows measured in the same pass that writes the sentence.

**DOES NOT LICENSE** — any verdict, and **not its own `Σ(10 of 10) = 698/48/43` as a campaign total**. That number's domain is one pass over round 39's logs plus two carried rows; it must never be added to round 40's 104 or to this document's 143.

### L10 `[A317]` — the `L = 13` doubling as a **relation**, with no numeral list imported (271 ls · `af6c36f75e6a` · `[L]` 1 s)

**PROVED (`[K]`, 0 axiom-free, `choice` 0, **no `def : Prop` at all**).** The push pipeline `a317_prefixMatchedDec_push_beyond` (`:112`), `a317_prefixMatchedDec_push_of_ge12` (`:124`), `a317_cutFreeBelowDec_push_ge12` (`:139`), `a317_cutFreeList8_succ_eq` (`:158`, for `L ≥ 12`), then `a317_doubling {L} (hL : 12 ≤ L) : |cutFree 8 (L+1)| = 2·|cutFree 8 L|` (`:183`) and `a317_cutFree8_L13_doubles : |cutFree 8 13| = 2·|cutFree 8 12|` (`:194`), plus `a317_deficit_doubling : d(13) = 2·d(12)` (`:203`) and **both-sided inhabitation at `L = 13`** (`:212` in, `:222` out — the all-`false` word in, a matched word out).

**It imports `A311` and not `A310`.** `grep -n '^import'` on the file returns only `A311…`-side imports, so the 2,576-numeral census is **never** in the elaboration term; the record's claim that the file "never mentions" the `2532`-era numbers holds. Its 15 `decide`-containing lines are single-word or `Nat`-inequality leaves.

**LICENSES** — the doubling as a **relation** for `L ≥ 12`, instantiated at `L = 13`, numeral-free; the deficit form; both-sided inhabitation; and — jointly with `[A314R]` and `[A315]` — the fact that `5152` now has three Lean derivations that do not share an argument, which is *route* independence over one shared transport, **not** module independence.

**DOES NOT LICENSE** — any `L > 13` value; any `∀ L` doubling; any use of A310's numerals; any `n ≠ 8` claim; and **not "three independent modules"**: `A314R` concludes through A310's `2576`, `A315` through the A297 collapse, `A317` through A311's parity kill, and all three share `a296_cutFreeBelowDec`'s transport.

**AXIOM PROFILE** — `[propext, Quot.sound]` **12** · `[propext]` **1** · `[]` **0** · `choice` **0** · `sorryAx` **0** · 13 rows, `12+1 = 13`; 13 theorems all printed, 1 `def` (`a317_deficit : Nat → Nat`, a function) not printed. **`choice` = 0 with 12 `omega`/`Int` rows is the third independent refutation of "the `Int` template costs `choice`"** (after `CaseI106` and `CaseI110`).

### L11 `[A314R]` — the repair: three routes to `5152`, a profile identity, and one construct the tool refuses to call `PASS` (428 ls · `36dc2a953dd6` · `[L]` 2 s / `[W]`)

**This row is two rows in the record and one file on disk.** The round-39 lane's snapshot (`444a11db…` → rewritten `5012fca9…`) was `REJECTED_BY_MEMORY` (§8.2). The repaired bytes are `36dc2a953dd67deea17a5e137518e57f`, 428 lines, 20,178 B, and were gated at `21:27:49` as **26 printed rows, 7 axiom-free, 12 inherited `choice`, `EXIT=0`, 2 s**.

**PROVED (`[K]`, 7 axiom-free).** `a314_cutFree8_L13 : |cutFree 8 13| = 5152` (`:203`); `a314_deficit_L12 = 1520` (`:211`), `a314_deficit_L13 = 3040` (`:216`), `a314_deficit_doubling` (`:221`), `a314_deficit_separation` (`:225`); both-sided inhabitation at `L = 13` (`:241`, `:246`, `:251`, `:257`); and the **profile recomputation** `400 − 144 − 144 + 64 = 176` over 7 count-triples with **zero** word enumeration (`:292`–`:339`), which is the only non-enumerative route to `176` in the campaign.

**The two kernel-engineering gotchas it documents, which are worth more than they look.** `unfold a314_deficit` at a **closed** `L` OOMs the kernel, because `(a296_cutFreeList 8 L).length` reduces through the entire `a296_allWords` census — fixed by proving a def-equal **free-`L`** lemma `a314_deficit_unfold (L) := rfl` (`:75`) and then `rw [a314_deficit_unfold 12]` + `congrArg`; and `rw [List.length_map]` on `List.map (fun w => w.push …)` OOMs — fixed by proving `a314_map_append_length {α β} (l) (f g)` **once at free `f g`** (`:199`) and instantiating. Neither is mathematics; both are the difference between a 2-second compile and a dead lane, and the first is the *inverse* of the rule round 40 learned from the rejection (do not `rw` through an enumerated list — do not `unfold` into one either).

**The construct the tool will not call `PASS`, and where I part company with the record's wording.** `:364` declares `def a314_honesty_boundary : Prop` — **nullary**, its docstring is *not* an OPEN marker ("The file's proved facts, conjoined (a real `Prop`, never `:= True`)") — and `:374` is `theorem a314_honesty_boundary_holds : a314_honesty_boundary`. Running the round-40 tool on the repaired bytes:

```
PROP3 total=2 declared-obligation=1 undeclared-obligation=1 … asserted=1 degrades=2
PROP3_NAMES DECLARED_OBLIGATION=['a314_wordProfileCountObligation']
            UNDECLARED_OBLIGATION=['a314_honesty_boundary'] OBLIGATION_ASSERTED=['a314_honesty_boundary']
DEFECT OBLIGATION_ASSERTED=a314_honesty_boundary (l364: a NULLARY `def : Prop` that a theorem/lemma/example asserts; the file is claiming the gap closed)
LADDER … defects=1 soft=1 => PASS_PARTIAL
MODULE_VERDICT A314CutFreeEightThirteen = PASS_PARTIAL
```

The record's acceptance text accepts the same bytes as `PASS` and explains that the printed row "proves a six-fact conjunction rather than asserting the `def`". Under the tool's own rule — class (b), an obligation appearing in a theorem's **statement** — that distinction does not exist: the theorem's *type* is the `def`. The verdict difference is `PASS` vs `PASS_PARTIAL`, i.e. exactly the one round 40 bought by splitting the classes. **Substantively the tool is right and harmless here** (all seven conjuncts are proved above) **and formally the record is wrong**: the same construct is a `DEFECT` in the round-40 section (§8.2, PC-3) and unremarked in the acceptance. I grade the row `PASS` on the kernel and **`PASS_PARTIAL` under the tool's rule**, and say which is which rather than choosing.

**Also countable:** the conjunction has **7** conjuncts (`:364`–`:372`: `deficit 12 = 1520`, `deficit 13 = 3040`, `deficit 13 = 2·deficit 12`, `|cutFree 8 13| = 5152`, `∃ w ∈`, `∃ w ∉`, `|cutFree 5 12| − |cutFree 8 12| = 176`), not six (§9 PC-2).

**LICENSES** — `5152` by a third Lean route (parity kill + A310's kernel `2576`); the deficit pair `1520 / 3040`; the profile recomputation **conditional on a bijection**; both-sided inhabitation; and the two gotchas as reusable method.

**DOES NOT LICENSE** — the profile recomputation as **certified**: `a314_wordProfileCountObligation` (`:360`) is the word↔profile counting bijection, marked `OPEN OBLIGATION (never asserted)` and never proved, so `176` by that route rests on an unproved identification of the word set with the profile sum; any `∀ L` deficit law; any `n ≠ 8`; any `L > 13`; and — the citation a reader is most likely to get wrong — **the number `5152` may not be attributed to the round-39 snapshot**. That file did not compile (22 kernel OOMs), its own `a314_cutFree8_L13` was one of 17 self-axiomatized rows, and the numeral now belongs to `[A314R]`, `[A315]`, `[A317]` and `[F9R40]`.

**AXIOM PROFILE** — `[]` **7** · `[propext]` **1** · `[propext, Quot.sound]` **6** · `[propext, Classical.choice, Quot.sound]` **12** · `sorryAx` **0** · 26 rows, `7+1+6+12 = 26`. **26 is the print-block count, not the theorem count: the file declares 28 theorems and prints 26** — the two omitted are `a314_deficit_unfold` (`:75`) and `a314_map_append_length` (`:199`), the two generic/free-variable helpers (§9 PC-7).

### 1.12 The eleven pairs, in one table

| lane | LICENSES (cite) | DOES NOT LICENSE (cite) |
| :--- | :--- | :--- |
| `[CI110]` | closed form (`:151`); `cap+1` at every `t`; 6 verbatim uniforms (`:193`…`:274`); 18 witnesses (`:299`–`:371`); `ci110_witness_agreement` (`:401`) | the implication (`:414` is `OPEN`); family 18 in the ledger; bands 2/3; clause truth; `cap110` as theorem; "`omega` costs `choice`" (**0** here) |
| `[GATE40]` | three-class `def : Prop` ruler; kernel-OOM axis (`22+3=25`); `le_rfl` on de-commented text; `def`-row axis | any mathematics; any lane verdict; **its own 82/82** (now 74/82 — §8.2) |
| `[CI109]` | one-step law (`:108`); `\|Δexcess\| ≤ 10t−1` (`:128`); `cap105 4 = 109` (`:140`); `(4,1)` witness (`:149`); two *named* missing links (`:168`, `:180`) | the closure; the excess bound; family 18; "the blocker is one link"; `choice`-from-`omega` |
| `[S117]` | fibre-product preimage `↔` with computed exponent (`:120`); inhabited `(2,2,0b1010)`; zero `def : Prop` | MITM / half-exponent; compact fibre representation; a `Word (m+n)` type; **novelty of (1)/(2)** (`S104:353/:397/:412`) |
| `[R151]` | five `0-or-+1` laws for **all** states (`:143`–`:207`); both-direction `↔` (`:249`); rank-0 & revisit-≤1 slices; `tbBoard` witness (`:304`); master (`:323`) | N = 11 closure (the reduction is *equivalent*); unconditional rank-1 envelope; `undMult ≤ 2` from rank alone; global finiteness (false); `N ≥ 12` |
| `[A318]` | `L < 2k ⇒ dead` (`:83`); range collapse `L ≤ 11` (`:109`); threshold both sides (`:98`, `:141`); `L ≤ 15` collapse (`:170`); doubling `L ≥ 16` (`:258`) | **`39340`** (`:308` bare); any enumerated `L > 15`; `n ∉ {5,8,10}`; transfer matrix; `C < 2`; **"two independent modules"** (§9 PC-1) |
| `[BP154]` | first-passage recurrence (`:289`); containment (`:342`); parity/bound gate (`:357`); `F(3,1)=1`, `F(4,2)=2`, `F(5,3)=3` (`:381`–`:387`) | reflection `n·F = k·fiber`; ballot quotient; `o(N)`; midpoint; highway; **revival of B′** |
| `[F9R40]` | three code-disjoint routes → `5152/10304/39340`; q-law at q = 7–10 and `UNDECIDED` at 11; the **vacuity measurement** (§5); retraction of its own §3.3 | any theorem; `39340` as theorem; `q ≥ 12`; `TMIN=5` as measurement (published slice: **3**); a different transport |
| `[D12]` | 12 pairs; three `Σ` domains as a *demonstration* of same-pass measurement | any verdict; **`698/48/43` as a campaign total** |
| `[A317]` | doubling as a **relation** `L ≥ 12` (`:183`); `L = 13` (`:194`); deficit (`:203`); both-sided inhabitation (`:212`, `:222`); imports A311 only | any `L > 13`; `∀ L` doubling; A310's numerals; `n ≠ 8`; **"three independent modules"** |
| `[A314R]` | `5152` by a third route (`:203`); deficits `1520/3040` (`:211`, `:216`); profile route to `176` (`:318`–`:339`); both-sided inhabitation; two kernel gotchas (`:75`, `:199`) | the profile route as **certified** (`:360` open); `∀ L` deficit law; `n ≠ 8`; `L > 13`; **any attribution of `5152` to the rejected snapshot**; `PASS` *under the tool's own rule* |

### 1.13 Verbatim signatures

```
[CI110] def  excess110 (t : Int) : Int := 28 * t - 4 + 2 * ((t - 1) / 2)          --  :146
        theorem excess110_eq_cap_plus_one (t : Int) : excess110 t = cap110 t + 1 --  :151
        theorem excess110_linear_bound (t : Int) (ht : 4 ≤ t) : excess110 t ≤ 29 * t -- :157
        def  caseI110_q8_full_linear_excess_open : Prop := ∀ {t P w M H}, … ≤ H   --  :414 (BARE, docstring :408 `OPEN`)
[CI109] theorem ci109_cap105_t4 : cap105 4 = 109                                  --  :140 (0 axioms, `decide`)
        def  ci109_step_closure_open_obligation : Prop := ∀ {t L d c}, …          --  :168 (BARE)
        def  ci109_q8_full_linear_excess_open_obligation : Prop := …              --  :180 (BARE)
[S117]  theorem s117_reach_iff_fibre (m n : Nat) (w : Nat → Bool) (p : Point) (d : Direction) :
            wordTrace w (m + n) = (p, d) ↔ ∃ p₁ d₁ p₂ d₂,
              wordTrace w m = (p₁, d₁) ∧ wordTrace (s104_shift w m) n = (p₂, d₂) ∧
              p = addPoint p₁ (s104_rotPoint (m + 2 * s104_countTrue w m) p₂) ∧
              d = s104_rotDir   (m + 2 * s104_countTrue w m) d₂              --  :120
[R151]  theorem r151_revisitCount_step (s : State) (N : Nat) :
            revisitCount s (N + 1) = revisitCount s N ∨
            revisitCount s (N + 1) = revisitCount s N + 1                     --  :174
        theorem r151_N11_step_obstruction_eq_firstEdge :
            Round150.r150_N11_step_obstruction_open ↔
              r151_N11_step_obstruction_firstEdge                             --  :249
        theorem r151_tbBoard_N10_N11_witness : … ∧ revisitCount tbBoard 11 = 1 ∧ … -- :304 (0 axioms)
[A318]  theorem a318_cutFreeBelowDec_10_eq_5_range (L : Nat) (hL : L ≤ 11) :
            ∀ w : a296_Word L, a296_cutFreeBelowDec 10 w = a296_cutFreeBelowDec 5 w -- :109
        theorem a318_width6_live_at_12 : ∃ w : a296_Word 12, a296_prefixMatchedDec 6 w = true -- :141
        def  a318_cutFree10_L16_first_cell : Prop := (a296_cutFreeList 10 16).length = 39340 -- :308 (BARE)
[BP154] theorem bp154_prefixFirstPassage_succ (n k : Nat) :
            bp154_prefixFirstPassage (n + 1) (k + 1)
              = bp154_prefixFirstPassage n k + bp154_prefixFirstPassage n (k + 2) -- :289
        theorem bp154_prefixFirstPassage_pos_implies (n k : Nat) :
            bp154_prefixFirstPassage n k > 0 → k ≤ n ∧ n % 2 = k % 2          --  :357
[A317]  theorem a317_doubling {L} (hL : 12 ≤ L) :
            (a296_cutFreeList 8 (L + 1)).length = 2 * (a296_cutFreeList 8 L).length -- :183
        theorem a317_cutFree8_L13_doubles :
            (a296_cutFreeList 8 13).length = 2 * (a296_cutFreeList 8 12).length -- :194
[A314R] theorem a314_cutFree8_L13 : (a296_cutFreeList 8 13).length = 5152        --  :203
        def  a314_wordProfileCountObligation : Prop :=
               (a296_allWords 12).countP a311_cutByOnly6Dec = 176                --  :360 (BARE, `OPEN`)
        def  a314_honesty_boundary : Prop := … (7 conjuncts) …                    --  :364
        theorem a314_honesty_boundary_holds : a314_honesty_boundary               --  :374 (asserts the `def`)
```

---

## 2. Per-lane: the dispatch ledger, checked additively, and the one place it does not close

### 2.1 Ten dispatched, nine tallied, one rejected row about the previous round, two extra rows

Round 40 dispatched **10** lanes (`:8211`, `10/10 concurrency`, all `pi`, zero Codex, zero `antigravity`-as-subagent), and its dispatch table (`:8215`–`:8230`) names each. Measured against artefacts:

| # | lane | owned deliverable | outcome | evidence |
| -: | :--- | :--- | :--- | :--- |
| 1 | P1 | `A317CutFreeEightThirteenSymbolic.lean` | gated `PASS`, **reported under its own heading** | `round39/gate_A317.log`, 13 rows |
| 2 | P2 | `A318CutFreeTenCollapseRange.lean` | `PASS` 19/19 | `round40/gate_A318.log` |
| 3 | P3 | `Round151CorridorElevenStepLaw.lean` | `PASS` 15 rows (13 thm + 2 def) | `round40/gate_Round151.log` |
| 4 | P4 | `CaseI109Family18Q8LinearExcessStep.lean` | `PASS` 8/8 | `round40/gate_CaseI109…Step.log` |
| 5 | P5 | `CaseI110Family18Q8LinearExcessClosed.lean` | `PASS` 37/37 | `round40/gate_CaseI110.log` |
| 6 | P6 | `S117TraceConcatDecomposition.lean` | `PASS` 11/11 | `round40/gate_S117…Decomposition.log` |
| 7 | P7 | `BP154BallotFirstPassage.lean` | `PASS` 14/14 | `round40/gate_BP154.log` |
| 8 | F8 | `gate_round40.py` + `GATE_TOOL_ROUND40.md` | `PASS` (tool) | run by the Lead **and** by me 5× |
| 9 | F9 | `fam_census_round40.py` + `F9_ROUND40.md` | `PASS` as `EVIDENCE` | not run by me |
| 10 | F10 | `PREPRINT_V11_DELTA_V12.md` | delivered, issues no verdicts | `[D12]`, footer verified |

`10 = 7 gated Lean lanes (P1–P7) + 1 tool + 1 evidence + 1 paper` ✓, and `:8399`'s tally of **9** = the same list **minus P1**. Both are true; **neither is stated with the other in one sentence**, and the campaign's additive rule was written at `:8040` precisely to make this addition compulsory. This is the C5/C6 class of defect — a count and its own list disagreeing — in its fourth consecutive round. The residual is small and I record it as a **counting** defect, not a provenance one: no verdict moves, and §8.3 carries the separate question of who wrote P1's file.

**Separately, and never in the same numerator: round 40 gated one row about a *round-39* lane** — `A314`'s snapshot, `REJECTED_BY_MEMORY` (`:8183`–`:8209`), which is why round 39's ledger stays at **13** gated rows *with* `A314` in it (as re-accepted at `:8414`) and round 40's stays at **9** (`:8399`), and the same file appears in both under two different verdicts and two different md5s. That is not double counting; it is two snapshots, and it is the reason §8 exists.

### 2.2 Where the record's own arithmetic can be checked and it reconciles

`:8254`, `:8275`, `:8302`, `:8320`, `:8349`, `:8385`, `:8399` each print a running tally and each is internally consistent with the row it adds: `1`, `2+1 rejected`, `3+1`, `5+1`, `6+1`, `8+1+1 retraction`, `9+1+1`. Seven consecutive tallies, no C5/C6 defect inside them. **The defect is only at the boundary** — `10 dispatched` (`:8211`) vs `9 rows` (`:8399`) — and it is the boundary that a reader quoting "round 40 produced nine rows" inherits.

---

## 3. LEAD-PROSE-CORRECTION, continued: **the Lead's brief is a hypothesis, not an axiom**

Round 30's `A297` is the campaign's founding instance and it is worth restating in one line, because round 40 repeated its shape: **A296's prose said the cut-free counts at `L = 6, 8, 10` were `43, 172, 688`; the lane measured first, found `48`, and put the refutation in the kernel as `a297_L6_not_43`** (`CAMPAIGN_STATE.md:309`–`:330`, `A297CutFreeDensityThreePoints.lean`). `43` was never a count — `172/256 = 688/1024 = 43/64` in lowest terms, and the prose had extrapolated a reduced numerator one row downward. The Lead re-derived `48` by a from-scratch Python transport before accepting, and the conclusion recorded there is the one this section inherits: *a lane that "corrects" a previous lane is exactly where a Lead must compute independently*.

**Round 40's instance.** The P2 brief said the width-10 window's new widths were "`k = 6, 8, 10`". `a296_cutFreeBelowDec n` is `(List.range n).all (fun k => …)` (`A296CutFreeSurvivorType.lean:130`–`:131`), so at `n = 10` the tested widths are `1 ≤ k < 10` and **`k = 10` is not in the window at all**. Relative to `n = 5` (`1 ≤ k < 5`) the new widths are `5, 6, 7, 8, 9`, of which `5, 7, 9` are odd and dead under A316's parity lemma, leaving **`6` and `8`**. The lane did the arithmetic, wrote a `CONFLICT REPORT`, and proved the theorem about the two widths that exist (`CAMPAIGN_STATE.md:8359`, `A318…:83`–`:170`). **The brief's error was not cosmetic**: had the lane encoded `k = 10`, the range theorem would have carried a vacuous extra conjunct and the `L ≤ 11` bound would have been justified by the wrong reason.

| round | whose prose | what it said | what the bytes say | who caught it | cost of not catching |
| :-: | :--- | :--- | :--- | :--- | :--- |
| 30 | A296's header (`:244`) | `L = 6 → 43` | `48` (`a297_cutFree_count_L6`) | lane P5, verified by the Lead by a third route | a wrong first point of a two-point "plateau" |
| 40 | the Lead's P2 brief | new widths `6, 8, 10` | `6, 8` (`List.range 10`) | lane P2, `CONFLICT REPORT` | a vacuous conjunct; a range theorem true for the wrong reason |
| 40 | the Lead's P6 brief | S104 proved the split "only for the abstract algebra" | `S104…:353/:397/:412` prove it for the real functions | lane P6 | part of a lane's novelty budget |
| 40 | the Lead's P5 brief | "`omega` inherits `Classical.choice` — report the count" | count is **0** | lane P5 | the sentence is now refuted three times (`CaseI106`, `CI110`, `A317`) |
| 40 | the Lead's P1/P7 brief | `d(L+1) ≥ 2·d(L)` universally; fibre index `(N+q)/2` | false (A310 proved the break); accepted convention is `(N−q)/2` | lanes P1/P7 | the second failure mode is a **false theorem**, not a false remark |

**The rule this section asks the release body to state, and it is not modesty.** Five briefs in two rounds were wrong; four of the five were caught by the lane, which is the system working; the fifth would have produced a *false theorem* and was caught only because a lane refused. **A brief is a hypothesis with a provenance, and the provenance is "the Lead read something", not "the source says".** The operational consequence the campaign has already adopted (`:8511`, the round-41 standing conflict rule) is the right one and should stay in every brief: *if the brief is wrong, write `CONFLICT REPORT:` and prove the truth*.

---

## 4. The metric defect: a `Σ` over a subset that reads like the archive

**This section is about a measurement of ours, not about mathematics, and the distinction is the point.** A `Σ` that silently drops an excluded row is not a mathematical error and must never be filed with one, because a mathematical error is falsified by a counterexample and this is falsified only by reading the aggregator's source. Round 40 found it in its own tool; I measured it in both directions and it is worse than one-directional.

### 4.1 What the round-40 record says, and what the source does

`CAMPAIGN_STATE.md:8300`: `PROP3_SIGMA` reads `declared-obligation=4 undeclared-obligation=0 … obligation-asserted=0` while the per-module line for `A314` reads `UNDECLARED_OBLIGATION=[…] OBLIGATION_ASSERTED=['a314_honesty_boundary']`. Cause, `scripts/gate_round40.py:1640`–`:1646`:

```
def sigma(recs):
    inc = [r for r in recs
           if r["verdict"] in ("PASS", "PASS_PARTIAL") and r["log"] is not None]
    exc = [r for r in recs if r not in inc]
    …
```

So the aggregate is over `inc`, and a `REJECTED_BY_MEMORY` record contributes `0` — including to the `asserted` column that its own per-module line increments. **The one module in the archive that carries an assertion was the one module excluded from the count of assertions.**

### 4.2 Both directions, measured, with the tool's bytes held constant

Two runs of the **same file** (`3b83e06a2aa818b10077ac593a90ee52`, unchanged) against the **same archive path**:

| field | `GATE_TOOL_ROUND40.md` §6 (21:23) | my `--all` (21:56) | delta |
| :--- | --: | --: | --: |
| `AGGREGATE_PARTITION` | `all_pass=2 partial=0 rejected=1` | `all_pass=2 partial=1 rejected=0` | 1 row moves class |
| `GATE_VERDICT` | `REJECTED_PRESENT` | `PARTIAL_PRESENT` | — |
| `SIGMA included=` | *not printed in that block* | `3` | — |
| `PROP3_SIGMA … obligation-asserted=` | `0` | `1` | **+1** |
| `SIGMA_TOTALS printed=` | `278` | **`304`** | **+26** |
| `SIGMA_TOTALS zero-axiom-rows=` | `8` | **`15`** | **+7** |
| `SIGMA_TOTALS AXIOM-FREE-THEOREMS=` | `8` | **`15`** | **+7** |
| `SIGMA_TOTALS choice-rows=` | `15` | **`27`** | **+12** |

Every delta is exactly `A314`'s contribution (`[A314R]`: 26 printed, 7 axiom-free, 12 `choice`). **The same `Σ` line can print `obligation-asserted=0` or `=1`, and `printed=278` or `=304`, with no mathematics changing and no byte of the tool changing** — only a verdict word in a different column, which itself moved for a reason that has nothing to do with the theorem (§8.2). A reader who quotes `SIGMA_TOTALS` without the archive state has quoted nothing.

### 4.3 The instruction, and how much of it is implemented

Round 40's close instructs round 41's F8 (`:8300`): *the sigma line must print `excluded_modules=[…]` (or a `SIGMA_SCOPE=` clause) so that a `Σ` over a subset can never be read as a `Σ` over the archive.* Measured today:

* **`--all` (non-quiet)** prints `SIGMA included=3 excluded=0 unmeasured=0` and, per the source at `:1673`–`:1681`, one `SIGMA_EXCLUDED module=… verdict=…` line **per excluded record** — but **not** an `excluded_modules=[…]` list on the same line as `PROP3_SIGMA`, and there is nothing to print today because `exc` is empty.
* **`--quiet`** prints **neither** `included=`/`excluded=` **nor** any `SIGMA_EXCLUDED` line — it goes straight from `AGGREGATE_WART_CHECK` to `PROP3_SIGMA` and `SIGMA_TOTALS` (source `:2699`–`:2714`). So the mode that a scripted reader uses is exactly the mode with no scope clause.

**So the instruction is half-implemented and its half is in the wrong mode.** The correct requirement, and the one the release body should state, is stronger than either: **a `Σ` line must print its own domain on its own line** (`SIGMA_SCOPE included=[names] excluded=[names]`), in *every* mode, because a count of exclusions is not a name list and a scope clause that disappears under `--quiet` will be quoted without it.

### 4.4 Two further rulers that mislead in the same family, both measured

1. **`grep -c warning <log>` returns 1 for every round-40 Lean log, and it is the command line.** All six logs' sole `warning` hit is `-DwarningAsError=true` in the `# LEAD-GATE` header (`gate_CaseI110.log:1` etc.). A naive warning ruler reports one warning per module; the truth is **zero**. This is the D5 "which ruler is quoted" defect, in a place where the answer is the difference between "`-DwarningAsError=true` held" and "it did not".
2. **`printed` is a print-block count, not a theorem count, and the two differ in two of eleven rows.** `[A314R]` declares **28** theorems and prints **26**; `[R151]` prints **15** rows for **13** theorems plus **2** `def : Prop`. Both are correct *as printed* and both are wrong if read as a theorem count — the exact failure `Round148` was corrected for in round 38, recurring twice in one round.

---

## 5. The `∀` that was empty: `r150_N11_counterexample_confines` and the reporting rule it produced

### 5.1 The theorem, and what it says at the statement level

`Round150CorridorSymbolicReduction.lean:260`–`:266`:

```
theorem r150_N11_counterexample_confines (s : State)
    (hr11 : rUsedUpTo s 11 ≤ 1) (hrev11 : 2 ≤ revisitCount s 11) :
    rUsedUpTo s 10 = 1 ∧ revisitCount s 10 = 1 ∧
    rUsedUpTo s 11 = 1 ∧ revisitCount s 11 = 2 ∧
    VupTo s 11 = VupTo s 10 ∧ EupTo s 11 = EupTo s 10 ∧
    firstEdgeAt s 10 = false ∧ freshLand s 10 = false
```

`[K]`, proved from `Round149`'s imported `r149_N10_cell_empty` plus monotonicity, the 1-Lipschitz law, three-way conservation, `VupTo ≥ 1` and the tree shape — **no `decide` anywhere in the file** (`grep -n '\bdecide\b'` returns two lines, both in the header's prose at `:80`–`:81`). The implication is real: drop the realizability filter and **1088** of **1216** premise-carrying colour sequences violate the conclusion (`F9_ROUND40.md:336`–`:339`).

### 5.2 The census, and the number that was never printed beside the theorem

`R150_CONFINE=MATCH` (`F9_ROUND40.md:322`–`:339`, quoted at `CAMPAIGN_STATE.md:8447`–`:8449`):

```
antecedent over realizable pairs: 0 (violations 0, VACUOUS)
over ALL colour sequences:        antecedent 1216, conclusion violations 1088
non-vacuous step-law slice rev(10) ≤ 1: 128 instances, conclusion violations 0
```

Three numbers, three different meanings, and only the middle one is about the theorem as written:

* **0** — the number of **realizable** states at horizon 11 with `r(11) ≤ 1 ∧ rev(11) ≥ 2`. This is the number that decides whether the theorem says anything about an ant.
* **1216 / 1088** — premise instances and conclusion violations over *all* `4 × 2^11 = 8192` colour sequences. This is what makes the statement non-trivial as a formula, and it is also the proof that the realizability filter is load-bearing.
* **128 / 0** — a slice where `rev(10) ≤ 1` is available as an input; this is where the rank-1 / one-revisit → two-revisit *arithmetic* is non-vacuously confirmed. All 128 are non-realizable, so this confirms algebra, not a state.

**`[R151]`'s own witness arrives at the same place from the other side.** `r151_tbBoard_N10_N11_witness` (`:304`) pins `tbBoard` at `rev(10) = 1` **and** `rev(11) = 1` — the sharpest board in the dictionary never satisfies the confinement's premise, which is now a kernel fact and no longer a census claim.

### 5.3 Why this is the campaign's own worst failure mode, and the rule it forces

The campaign's briefs have banned vacuous `∀ … →` for twenty rounds; the ban is enforced by asking for an inhabited witness. `Round150` **had** an inhabited witness — `r150_N10_rank_one_witness`, axiom-free, at `N = 10` — and it witnessed the *other* cell. The confinement's premise was inhabited by nothing, and the acceptance text ("pins every N = 11 counterexample") was written one round before the census that could have refuted it, and was written by the same person who wrote the vacuity ban.

**The rule, adopted here and written so the next round can apply it mechanically without a census**: *a theorem whose statement is an implication must be filed with its **realizable premise instance count**, printed beside it, in the same row — `0` is a legal count and it changes the sentence from "pins every counterexample" to "would pin every counterexample, and by the campaign's own census there is none at this horizon".* Round 41's P5 brief (`:8509`) carries exactly this instruction, which is the first time the rule has been operationalised instead of asserted.

**And a second consequence that must not be lost:** the `N = 11` cell is now *believed empty* by an external census and *formally open* in the kernel, and both of those are correct simultaneously. `r150_N11_cell_empty_of_step_obstruction` (`:320`) still says the cell is empty **if** `r150_N11_step_obstruction_open` holds, and `[R151]` proves that obstruction equivalent to its own `firstEdgeAt`-only form. So the campaign holds: a two-direction equivalence between two open statements, plus an external measurement that neither is needed at this horizon. **Neither may be quoted as "N = 11 is settled."**

---

## 6. Route ledger, per front

| front | what moved in round 40 | what it cost | what is still open, in one line |
| :--- | :--- | :--- | :--- |
| **A — width / `cutFree`** | `n = 10`'s collapse is now a **range** (`L ≤ 11` to width 5, `L ≤ 15` to width 8) with its threshold **proved** from both sides at `L = 12`; `L = 13` has **three** Lean routes (`A314R` parity+A310, `A315` recurrence, `A317` numeral-free push); the census ladder `1376/2576/5152/10304/20608` is A318's **transport** of A315 | 2 s + 1 s + 2 s; 3 modules; 0 new enumeration | **`\|cutFree 10 16\| = 39340` is still a bare `Prop`**; no `L > 15` enumeration; no `n ∉ {5,8,10}`; the profile route to `176` rests on an **unproved bijection** |
| **B — candidate geometry** | nothing this round | 0 | unchanged from round 39: no sufficiency anywhere; front B relocated, not closed |
| **B′ — voltage walk** | `BP153`'s missing item 2 **closed as a recurrence** `F(n+1)(k+1) = F(n,k) + F(n,k+2)`, with containment, a parity gate and three numerals | 2 s | the reflection identity `n·F = k·fiber`; any ballot quotient; B′ **retired** and unenlarged |
| **C — corridor** | five `0-or-+1` step laws for **all** states and horizons; the N = 11 obstruction's redundant `freshLand` disjunct removed by a both-direction equivalence; the N = 11 confinement's **vacuity** established by census and the acceptance amended | 1 s, no configuration `decide` | `corridor_global_open`; `r151_N11_step_obstruction_firstEdge` (equivalent to Round 150's, equally open); the unconditional rank-1 envelope |
| **D — family ladder** | family 18's q = 8 RHS closed as `excess110 = cap110 + 1`; the obligation **de-duplicated into two named links** (bands 2/3 absent from `CaseI105`; `pred105`/`phi105` closure); a second, independent one-step law for the same obligation | 3 s + 71 s | **families admitted to the ledger this round: 0.** Bands 2/3 still absent; the implication still unproved; `cap110` still evidence |
| **E — SAT / periods** | nothing | 0 | unchanged from round 39's retraction: `P = 28…38` UNVERIFIED; no period exclusion licensed |
| **tool / audit** | three-class `def : Prop` ruler; kernel-OOM as its own axis; `le_rfl` detector; **and the finding that its own self-test is input-bound** (§8.2) | 4 runs (mine) + 1 run (F8's) | `SIGMA_SCOPE`/`excluded_modules` (§4.3); **pin every input's md5, not only the predecessor's** |
| **paper** | this file: eleven pairs, one vacuity amendment, one metric defect filed as a metric defect, one overwrite recorded as an overwrite | — | §10's list |

**The one-sentence state of the campaign after round 40, and it is deliberately narrow:** *every front ended the round with the same number of admitted theorems about the ant as it began with — zero — and the round's measurable progress is that one open obligation became two, one obstruction lost a redundant disjunct, one premise was shown to have no instance, and one gate log stopped existing at the path that cited it.*

---

## 7. Daytona RTX 5090 — a **paused instrument**, tenth consecutive round with no new data

Unchanged, re-measured, no interpretation needed:

```
$ ls -la --time-style=full-iso research/daytona-2026-12-08/     (12 entries)
drwxr-xr-x … 2026-12-09 22:56:05 … .
-rw-r--r-- 1 root root 45591 2026-12-09 22:56:32.221089811 +0800 DAYTONA_CROSSCHECK_ROUND23.md
-rw-r--r-- 1 root root 35440 2026-12-09 23:01:51.396044860 +0800 SUMMARY.md
$ find research/daytona-2026-12-08 -newermt '2026-12-09 23:01:52'      →  (empty)
```

`SUMMARY.md` is still `35,440 B` and still the newest entry, bit-for-bit the state delta 12 measured. The record's own count is nine at `:8185`; this is the tenth. **No measurement was added, no cross-check was re-run, and the release body's Daytona paragraph must keep the archive's `D8` caveat** (`SUMMARY.md:404`: the `T_entry` median `9,977` is "consistent but unverified … cannot be re-derived from bucket counts alone"), i.e. min/mean/max may be quoted with the caveat and `9,977` may **not** be quoted as measured.

---

## 8. Provenance: three modules, three different kinds of trouble

### 8.1 The table, because a release body will cite these three and they are not alike

| module | md5 | lines / bytes | who, when, where | what is actually gated | trouble |
| :--- | :--- | ---: | :--- | :--- | :--- |
| `Round139RankOneRungNine` | `dee5191586e754c99291ec61ca2ba5de` | 856 / — | round-29 lane P6, installed `09:53`, gated by the Lead `EXIT=0` in **84 s**, `63/63`; **re-logged in round 31** because its compile log had never been archived (`:6325`); md5 stable across the re-compile | `research/gate-logs-2026-12-10-round31/` (re-created log) | none open — this is the settled case, and the 84 s is why the ≤ 8-word `decide` rule exists |
| `A317CutFreeEightThirteenSymbolic` | `af6c36f75e6aee55c2d30c9ece426fed` | 271 / 12,996 | **two claims**: round-40 dispatch P1 (`:8218`), and "dispatched from thread `e471e7a2…`, **not** round 39's `abaeac27…`; not one of the 14 lanes in this round's ledger" (`:8420`); gated `21:30:20`, `13/13`, logged in the **round-39** archive dir | `round39/gate_A317.log` = `round41/r41_A317…lean.log`, `effbb68ac0955340fb4c0db9bbeb8aa7` | **authorship `[U]`**; one file, two provenance sentences, no line-level attribution |
| `A314CutFreeEightThirteen` | three lives: `444a11db05cf…` (vanished) → `5012fca9d73d…` (ungated) → **`36dc2a953dd67deea17a5e137518e57f`** (accepted) | 421 → 418 → 428; 19,571 → 19,541 → 20,178 B | round-39 lane P1, gated `20:50:41` → `REJECTED_BY_MEMORY`; rewritten `20:51:51`; repaired and re-gated `21:27:49` → `26/26` | **the rejection log no longer exists at its cited path** (`[W]`); the acceptance log exists twice (round-39 dir + round-41 dir) | **§8.2** |

### 8.2 The overwrite, proved from the tool's own failing selftest rather than from reading logs

**The fact.** `research/gate-logs-2026-12-10-round39/gate_A314.log` at `21:27:49`:

| | before (as cited by round 40) | after (on disk now) |
| :--- | :--- | :--- |
| md5 | `523936c234a8bc763bfcf161fac5b55b` | **`05d3fe74a9d624826252992cbec9af2e`** |
| bytes / lines | 6,017 / 77 | **2,295 / 26** |
| line 1 | `# LEAD-GATE A314CutFreeEightThirteen 2026-12-10T20:50:41+08:00 lean -M1536 -DwarningAsError=true` | `'LangtonsAnt.A314.a314_evOd_lengths' depends on axioms: [propext, Classical.choice, Quot.sound]` |
| line 2 | `EXIT=1 wall=12s` | a second axiom row |
| kernel-OOM markers | **22** | **0** (`grep -c 'excessive memory'` = 0) |

The current bytes are **identical** to `research/gate-logs-2026-12-10-round41/r41_A314CutFreeEightThirteen.lean.log` (same md5), i.e. the acceptance run of the repaired source was placed at the path that held the rejection. **The old digest now survives in exactly one place on this filesystem: `research/GATE_TOOL_ROUND40.md:123`, inside the sentence asserting it.** `grep -rn '523936c234a8bc763bfcf161fac5b55b' --include=*.md .` returns **one** hit and it is that line. So the round-40 `REJECTED` row's entire evidential base is `[W]` + `[P]`: the numbers are preserved in two prose blocks (`CAMPAIGN_STATE.md:8187`–`:8209`, `GATE_TOOL_ROUND40.md:117`–`:141`) and nowhere in bytes.

**The independent proof, and it costs one command.** With the tool's own bytes unchanged (`3b83e06a2aa818b10077ac593a90ee52`), `--selftest` returns **74/82** and the **8** failures are:

```
pos_a314_log_memcap_counts        expected=kernel-oom/25/22/3/1  got=clean/0/0/0/none
pos_a314_log_sorryax_rows         expected=7                    got=0
pos_a314_log_printed_rows         expected=23                   got=26
pos_a314_log_wrapped_rows         expected=26/23                got=26/26
pos_a314_log_le_rfl               expected=1                    got=0
pos_a314_verdict_is_kernel_oom    expected=REJECTED_BY_MEMORY   got=PASS_PARTIAL
pos_a314_source_clean_log_dirty   expected=0/7                  got=0/0
neg_a314_log_is_not_clean         expected=!=clean              got=clean
```

`82 − 8 = 74`, `positive 52 − 7 = 45`, `negative 30 − 1 = 29` ✓. **Every failing control is a measurement of that one log or of the verdict derived from it; every fixture-based control still passes** (`pos_log_sorryax_with_clean_source`, `neg_memcap_is_not_a_theorem_failure` → `REJECTED_BY_MEMORY` on a synthetic log), so the OOM detector is intact and the archive is not. Note also that `MEMCAP_AUDIT` on the current log prints `class=clean … exit=none`, and the tool decides `exit=none` because **the header and `EXIT=` line that carried `EXIT=1` were themselves overwritten** — so the tool's `--all` run cannot even see that a compile once failed at that path, and prints `PASS_PARTIAL`.

**What this is and what it is not.** It is not evidence tampering: the repair is real, the bytes compile, `5152` is right, and the same Lead recorded the replacement in prose (`README.md:118` now lists the repaired md5 and `26/26`). It **is** the loss of the primary record for the campaign's only `REJECTED` verdict, and it is the exact failure mode `A314`'s own source md5 already suffered one round earlier (`444a11db…`, `[P]`, delta 12 §6 PC5). **Two rounds, two vanished digests, the same module.** The rule the release body should carry is therefore not "grade `[P]`" but the operational one: **a gate log is immutable and a re-gate writes a new file; a path that once held a verdict may never be reused for a different one.** `scripts/gate_round40.py --fix-move` already refuses to move a record onto an occupied destination (`FIX_MOVE_NOOP … why=DEST_PRESENT`) — the write that would have been needed here is the same guard, applied at the moment of gating.

### 8.3 `A317`: one file, two provenance sentences

`:8218` assigns `A317CutFreeEightThirteenSymbolic.lean` to round-40 lane P1 with a brief (redo A314's target without the 2,576-word list). `:8420` says the same file was "dispatched from thread `e471e7a2…`, **not** round 39's `abaeac27…`; it is not one of the 14 lanes in this round's ledger". Both sentences can be true about *different* rounds — `abaeac27…` is round **39**'s thread, so `:8420` excludes the file from round 39's 14-lane ledger, not from round 40's 10-lane one. The dispatch table then puts it at P1 anyway. Net effect: **the file is counted in round 40's dispatch (10) and not in round 40's tally (9)**, and no sentence resolves the difference (§2.1). The bytes are unambiguous (one file, one md5, `[L]`-gated twice by the same reader); the *authorship* is `[U]`, and a release body must cite the module and not the lane.

---

## 9. LEAD-PROSE-CORRECTIONS (round 40's seven)

Ordered by cost if a release body inherited the uncorrected version. **All seven are new this pass** — round 40 already absorbed the seven that delta 12 filed, and I re-read those seven against the bytes and do not reopen them.

| # | the record says | what is true | how I verified |
| :-: | :--- | :--- | :--- |
| **PC-1** | `:8357`: the census values are "`a315_census 11…14`, from a recurrence in a file **this lane never imported**" … "**Two independent modules, one ladder**" | **`A318CutFreeTenCollapseRange.lean:1` is `import A315CutFreeTransferRecurrence`.** The file uses five A315 names in its proofs — `a315_census_11/12/13/14` (`:268`, `:273`, `:278`, `:283`) and `a315_doubling_ge12` (`:290`) — each as `rw [a318_cutFreeList_10_eq_8_range …]` then `simpa [a315_census] using a315_census_<L>`. The values are **transports**, not a second census. The real independence is F9's three code-disjoint routes | `grep -n '^import'` on A318 → one line, A315; `grep -n a315` → 9 hits incl. the four `simpa` lines |
| **PC-2** | `:8414`ff.: the accepted theorem `a314_honesty_boundary_holds` "proves a **six-fact** conjunction" | **Seven** conjuncts (`A314:364`–`:372`): `d(12) = 1520`, `d(13) = 3040`, `d(13) = 2·d(12)`, `\|cutFree 8 13\| = 5152`, `∃ w ∈`, `∃ w ∉`, `\|cutFree 5 12\| − \|cutFree 8 12\| = 176` | read the seven `∧`-separated clauses; the record's own list at `:8414` names six |
| **PC-3** | `:8414`: "**no `def : Prop` row printed** (the printed row is the *theorem* `a314_honesty_boundary_holds`, which proves a six-fact conjunction **rather than asserting the `def`**)" — verdict `PASS` | Under the round-40 tool's own rule (class (b): a nullary obligation appearing in a theorem's **statement**) this is a **`DEFECT OBLIGATION_ASSERTED`** and caps the verdict at **`PASS_PARTIAL`**. Measured on the repaired bytes: `PROP3 … undeclared-obligation=1 … asserted=1 degrades=2`, `DEFECT OBLIGATION_ASSERTED=a314_honesty_boundary (l364 …)`, `LADDER … defects=1 soft=1 => PASS_PARTIAL`. The same construct is filed as a defect for the **rejected** snapshot in the very same round (`GATE_TOOL_ROUND40.md` §2.3/C4) | ran `scripts/gate_round40.py --all` and `--quiet`; read `:364`, `:374` |
| **PC-4** | `:8421`: the `A317` file contains "**18 `decide` occurrences**, all single-word or `Nat`-inequality" | **Neither standard ruler gives 18**: `grep -c '\bdecide\b'` = **15** lines; `grep -o '\bdecide\b' \| wc -l` = **22** occurrences. The substantive claim (no `decide` over a word list) holds | both rulers run on the file |
| **PC-5** | `:8396`: "`propext` **14/14**, `Quot.sound` on **10**" for `[BP154]` | **9** of 14 rows carry `Quot.sound`: `{propext, Quot.sound}` **9**, `{propext}` **5**, `9+5 = 14` | `gate_BP154.log` histogram, and `r41_BP154…lean.log` reproduces it |
| **PC-6** | `GATE_TOOL_ROUND40.md` §4/§6: `SELFTEST_PASS=82/82`, `SELFTEST=OK`, `covered_by_controls=yes`; `GATE_VERDICT=REJECTED_PRESENT`, `SIGMA_TOTALS printed=278 … choice-rows=15` | True of that run and **no longer reproducible**: today `74/82`, `SELFTEST=FAIL`, `covered_by_controls=NO`, `PARTIAL_PRESENT`, `printed=304 … choice-rows=27`, `REGRESSION_EXPECT_OK=2/3`. **The tool's bytes are unchanged**; the eight failing controls are all measurements of the overwritten log (§8.2) | `--selftest` and `--all` run twice, byte-identical, exit 1 measured without a pipe |
| **PC-7** | `:8414`: "**`printed = 26/26`**" for `[A314R]` | `26` is the `#print axioms` count; the file declares **28** theorems. The two unprinted are `a314_deficit_unfold` (`:75`, a `rfl` helper) and `a314_map_append_length` (`:199`, generic in `f g`). Both omissions are honest and neither is an obligation — but "26/26" read as a theorem fraction is 26/28 | `grep -c '^theorem '` = 29 lines, one of which is a docstring line beginning "theorem and is NOT `:= True`" → **28** theorems; `grep -c '^#print axioms'` = **26** |

**Two corroborations, stated so nobody re-opens them.** `:8337`'s "axiom-free (1) vs 3 rows" for `[R151]` is exact — I measure 3 zero-axiom rows of which exactly **1** is a theorem (`r151_tbBoard_N10_N11_witness`) and **2** are printed `def : Prop`s, so both numbers are right under their own rulers. `:8381`'s "`5152` and `10304` confirmed by three disjoint routes" is exact for F9's routes A/B/C (`F9_ROUND40.md:170`–`:186`) and **is not** a statement about module independence (§9 PC-1, §1 L10).

---

## 10. UNVERIFIED — what round 40 and this document did **not** settle, listed rather than omitted

1. **Every wall-clock time in the round-41 re-gate.** The eight `r41_*..lean.log` files carry **no header and no `EXIT=` line**, so their durations are `[U]`. Round 40's times (3 s, 1 s, 1 s, 1 s, 2 s, 2 s, 71 s) are `[L]` from the in-log `EXIT=0 wall=<n>s` second lines and are traced.
2. **Who wrote `A317CutFreeEightThirteenSymbolic.lean`.** Round-40 P1 (`:8218`) and thread `e471e7a2…` (`:8420`) both claim it; one file, one md5, no line-level attribution. `[U]` (§8.3).
3. **The `A317` `decide` count `18`.** Neither ruler reproduces it (15 lines / 22 occurrences). `[U]`, and the sentence should be struck or restated with a ruler named (§9 PC-4).
4. **`Round139` is settled but expensive.** `dee5191586e754c99291ec61ca2ba5de`, 856 lines, `63/63`, `EXIT=0` in **84 s**, one bare `Prop` (`r139_unicyclic_revisit_le_one_open`) never asserted, and its compile log was **never archived on the first gating** and had to be re-created in round 31 (`:6325`). Nothing about it is open; what is unverified is the *original* log, which never existed.
5. **`F9_ROUND38.md` §3.3 is superseded, not withdrawn.** Its maximum-revisit column reads `1` where the whole `rofL ≤ 1` set gives `5, 6, 7, 8` at `N = 9..12`; the column is marked superseded by `F9_ROUND39.md` and `Round149`'s kernel verdict is unaffected (`:8381`). I did not re-open round 38's file.
6. **`|cutFree 10 16| = 39340` is still a measurement.** `A318…:308` is a bare `def : Prop`, never asserted, never printed; F9 corroborates it by three routes (`[E]`); no kernel theorem states it. It enters no total in this document and round 41's P1 is briefed to prove or refute it (`:8501`).
7. **`A314R`'s profile recomputation is conditional.** `400 − 144 − 144 + 64 = 176` (`:292`–`:339`) is exact **given** the word↔profile counting bijection, and that bijection is `a314_wordProfileCountObligation` (`:360`), declared `OPEN … never asserted` and never proved. So `176` has one certified route (A312/A315's recurrence) and one uncertified one.
8. **`F9`'s internal control counts are `[转述]`.** `AXES 23/23`, `ASSERTIONS=32/32`, `CAUGHT=16/16`, `SELFTEST_PASS=32/32` are read from `F9_ROUND40.md:60`–`:66`, `:430`–`:461`; I did not run `fam_census_round40.py` and add none of them to any `Σ`.
9. **The `q = 11` clause law is undecided, not refuted.** `CaseI107` is a 12-clause band-1 *prefix* (3 clauses per heading, shifted); the `2q+2 / 4q+4` law predicts `24 / 48` and is `UNDECIDED` there. Four datapoints (q = 7, 8, 9, 10) is a line through four points, not a theorem.
10. **The `2q+2 / 4q+4` law remains unproved.** It holds at four measured rungs and is arithmetic coherence, not a theorem about clauses, at exactly the same evidential grade delta 12 assigned it.
11. **Every round-40/41 gate-environment claim** — the 31-directory `LEAN_PATH`, the 2-slot `/usr/local/bin/lean` flock, `-M1536 -DwarningAsError=true`, "0 warnings" — I verified only the *negative* half (0 `error` lines and 0 non-header `warning` hits in all six round-40 logs) plus the in-log command header. I ran **no** compile; the positive half is `[L]` on `LEAD_RECHECK.md`'s word.
12. **Round 41's own two landed rows are outside this document.** `gate_A320.log` (`A320CutFreeEightFourteenPush.lean`, `08ec9687…`, 11 printed rows, 0 zero-axiom, 0 `choice`) and `gate_S118.log` (`S118LayerTableOrbitAction.lean`, `6f362f6f…`, 15 printed rows, 10 zero-axiom, 0 `choice`) appeared at `22:05:19` and `22:05:57`, after my snapshot. They are not graded here and nothing in this document is inferred from them.
13. **Anything about the ant.** No trajectory, highway, period, density or asymptotic statement in this document is upgraded by any round-40 artefact. Round 40 added **no** theorem about the ant's behaviour, and the closest thing it has — the five step laws — says only that five counters move by `0` or `+1`.

---

## 11. Full digests, so every row above can be re-read without this file

```
research/CAMPAIGN_STATE.md                     8520 lines  1374930 B  736cc476593e999c3641c1fabf0e2f94   mtime 2026-12-10 21:54:03
  round-40 section                             :8181–:8461      round-41 section  :8463–:8520
  (first snapshot this pass, 21:53:59)         8459 lines  1366151 B  c0ce69318c00299a052cc5a4daa050e1

scratch-codex/persist-d/CaseI110Family18Q8LinearExcessClosed.lean        463 ls   19147 B  cdb6eb919ff10a9f3cd04e3bc626f52a
scratch-codex/persist-d/CaseI109Family18Q8LinearExcessStep.lean          200 ls    9747 B  33788f72f0ff7bcfd9a3ac91b3063f93
scratch-codex/persist-b/S117TraceConcatDecomposition.lean                194 ls    8329 B  de59213bceb73a2f4b7168ff36936382
scratch-codex/persist-c/Round151CorridorElevenStepLaw.lean               387 ls   19045 B  7d4ee5d677f0edc09a5bce8b3d539410
scratch-codex/persist-a-width/A318CutFreeTenCollapseRange.lean           353 ls   18423 B  3eaa010183a9144d4d5099ce535e71a7
scratch-codex/persist-bprime/BP154BallotFirstPassage.lean                411 ls   17400 B  e62ceb044d6d26f11b10926306d00901
scratch-codex/persist-a-width/A317CutFreeEightThirteenSymbolic.lean      271 ls   12996 B  af6c36f75e6aee55c2d30c9ece426fed
scratch-codex/persist-a-width/A314CutFreeEightThirteen.lean              428 ls   20178 B  36dc2a953dd67deea17a5e137518e57f
  A314 gated snapshots, gone:  444a11db05cf0f80b82a799b68f96714 (421 ls, 19571 B)  [P]
                               5012fca9d73d560084bb5d6dad67e642 (418 ls, 19541 B)  ungated rewrite
scratch-codex/persist-c/Round139RankOneRungNine.lean                     856 ls          dee5191586e754c99291ec61ca2ba5de
scratch-codex/persist-c/Round150CorridorSymbolicReduction.lean            430 ls          c017d646c1b26e4d7fa24fde910041b2

scripts/gate_round40.py                                                 2961 ls  139842 B  3b83e06a2aa818b10077ac593a90ee52
research/GATE_TOOL_ROUND40.md                                            461 ls   28604 B  51af48b3f4de98f11b58082c81b7d089
scripts/fam_census_round40.py                                           1999 ls   85942 B  4a3157f5b6491c7804fb472885241574
research/F9_ROUND40.md                                                   575 ls   28500 B  7499c998416188fcc82e21f4d8c46915
  SELF_HASH head -n 574 = d4424195dd7159b2662dcc5e921f9e31   VERIFIED
research/PREPRINT_V11_DELTA_V12.md                                       482 ls   80814 B  021d4f7b6ed895250d33aaa0518fd153
  footer head -n -3 = 388c92d5434c51e0ed7817a5879e9ed6      VERIFIED

research/gate-logs-2026-12-10-round40/  (6 logs, 21:09–21:23, each with a `# LEAD-GATE` header + `EXIT=0 wall=<n>s`)
  gate_CaseI110.log   37 rows (5 zero, 0 choice)   wall=3s
  gate_CaseI109…Step.log  8 rows (4 zero, 2 choice)  wall=71s
  gate_S117…Decomposition.log 11 rows (0 zero)     wall=1s
  gate_Round151.log   15 rows (3 zero, 4 choice)   wall=1s
  gate_A318.log       19 rows (2 zero)             wall=2s
  gate_BP154.log      14 rows (0 zero)             wall=2s
  (every log's sole `warning` hit is `-DwarningAsError=true` on line 1 — 0 real warnings)

research/gate-logs-2026-12-10-round41/  (14 entries @22:05; LEAD_RECHECK.md + 8 re-gate logs + 2 failed-attempt logs + 2 round-41 rows)
  8 re-gate logs: no header, no EXIT line; row counts 13/26/19/14/15/8/11/37 reproduce round 40 exactly
  2 failed attempts: r41_A317….log, r41_A314….log → `unknown module prefix 'A229WidthParityMaster'` (the 31-dir LEAN_PATH lesson)
  round-41 rows (outside this document's domain): gate_A320.log 11 rows · gate_S118.log 15 rows (10 zero)
  --selftest on gate_round40.py today: 74/82, positive 45/52, negative 29/30, SELFTEST=FAIL
  the 8 failures are exactly the 8 A314-log/verdict controls (§8.2)

research/gate-logs-2026-12-10-round39/gate_A314.log   NOW: 2295 B / 26 lines / 05d3fe74a9d624826252992cbec9af2e
  WAS (round 40's citation):  6017 B / 77 lines / 523936c234a8bc763bfcf161fac5b55b  [W]
  old digest survives only at research/GATE_TOOL_ROUND40.md:123   (1 hit, filesystem-wide)

daytona: research/daytona-2026-12-08/ 12 entries · newest SUMMARY.md 2026-12-09 23:01:51.396 +0800 · 35440 B
         find -newermt '2026-12-09 23:01:52'  →  empty
```

---

## 12. One licensed sentence

> **For every ant state and every horizon `N`, the campaign's five Front-C counters — used rank, distinct edges, distinct vertices, revisits and undirected multiplicity — each step by exactly `0` or `+1` (`Kernel: Round151CorridorElevenStepLaw.lean:143, :149, :160, :174, :207; master conjunction :323`), and the campaign did not establish that any of them stays bounded.**

**Why this one, and why not the three that look bigger.**

1. **It is the only round-40 statement with no premise, so it cannot be vacuous.** `∀ s : State, ∀ N : Nat, f (N+1) = f N ∨ f (N+1) = f N + 1` has an empty hypothesis set by construction. Compare the three rows that would have been more quotable: `[R151]`'s N = 11 reduction is *equivalent* to an open statement and proves neither side; `[A318]`'s `39340` is a bare `Prop`; and `Round150`'s confinement has a **zero-instance** premise (§5). A licensed sentence that cites a vacuous implication is precisely how this campaign got into round 40.
2. **Its own file's `∀` is inhabited where it can be, and I checked which branch.** `r151_tbBoard_N10_N11_witness` (`:304`, **axiom-free**) fixes `tbBoard` at `(V,E,r,rev) = (9,9,1,1)` at `N = 10` and `(10,10,1,1)` at `N = 11`, so the `+1` branch of `VupTo`/`EupTo` and the `=` branch of `rUsedUpTo`/`revisitCount` are each **realised by a real board**. The `+1` branch of `revisitCount` is not kernel-witnessed here; it is realised on `singleBlack` per F9's census (`F9_ROUND40.md:§2.2`), which is `[E]`. The sentence above claims the disjunction, not the branches, so it is safe either way — and this is exactly the kind of check that the vacuity rule exists to force.
3. **Its proof is symbolic and its `decide` budget is measured.** 8 `decide` occurrences in the file, exactly **one** of which is a `decide` tactic (`:310`, the fixed-board witness); no `decide` block enumerates configurations. So the statement is not a census wearing a `∀`.
4. **Its axiom cost is measured and small.** 4 `choice` rows, all inherited from Round-136/82/150 re-exports; 2 `{propext}`; 6 `{propext, Quot.sound}`; 3 zero-axiom rows of which 1 is a theorem. A reader can attack every numeral in it without any axiom.
5. **It is falsifiable by a finite computation, which is the strongest epistemic property any row in this campaign has.** One state where a counter dropped, or rose by two, refutes the conjunction outright. No other round-40 row can be refuted that cheaply.
6. **Why not `|cutFree 8 13| = 5152` / `|cutFree 8 14| = 10304`.** It is the campaign's best-corroborated *number* — three Lean routes, three external routes, `DISAGREEMENT_COUNT=0` — and two facts stop it being the sentence: the three Lean routes are **not three independent modules** (`A318:1` imports `A315`; `A314R` concludes through A310's `2576`; `A317` imports A311), so the independence is between *arguments* over one shared transport; and that transport, `a296_toBlock = (r,r,r,r)`, is not derived from any ant trajectory anywhere in this campaign. Quoted alone, `5152` invites a reading about the ant that nothing licenses.
7. **Why not `F(n+1)(k+1) = F(n,k) + F(n,k+2)`.** A genuine first-passage law, kernel-proved and independently brute-forced, but the file **declines** the reflection identity `n·F = k·fiber`, so citing it invites exactly the ballot-theorem reading it refuses to support.

**Three classes of claim this document does not make, named so their absence is not read as an oversight.** No highway statement, for any initial configuration, at any grade. No density law — the `43/64` value is a two-point measurement (`L = 8, 10`) and not a law at any other `L`, and no proved statement in this round bounds any growth constant by `C < 2` in either direction. No asymptotic rate: `A315`'s doubling is exact and finite, `A318`'s is exact past `L = 16`, and neither says anything about the limit.

<!-- footer. This file cannot contain its own digest. `wc -l` and `wc -c` cover the WHOLE file; the md5 covers it MINUS
     these three comment lines (`head -n -3`), and every field below is fixed-width so filling it changes no byte of the body:
     wc -l = 0650   wc -c = 0095747   md5sum(head -n -3) = 1fff513cdc70727775000d7d1c1a9fd2 -->
