# AUDIT — Round 27, lane F9: the mechanical gate, and the eight defect classes it keeps finding

**Snapshot: 2026-12-10 03:05 (+08:00)**, taken while five lanes (`S93`, `Round137`, `B149`,
`A294`, the `CaseI91` repair) were still writing. Every number below is a byte measurement at
that second, not a report paraphrase. This `.md` is a photograph; `scripts/audit_round27.py` is
the camera. Re-run it and the table moves — the defect *classes* do not. Where a lane
overwrote its own evidence between two runs, **both** readings are recorded instead of the
convenient one (§3.8, §10).

Files written, and **only** these two:

* `scripts/audit_round27.py` — stdlib only, deterministic, 32 self-test assertions that run on
  **every** invocation and abort with exit 2 if one fails. It never runs Lean, never runs
  `lake build`, never opens any file for writing (proved from its own AST, §7.1), never touches
  a `.lean` file, `research/CAMPAIGN_STATE.md`, or the git index.
* `research/AUDIT_ROUND27.md` — this file.

---

## 1. What the tool does, and how to run it

```bash
cd /root/langtonsant
python3 scripts/audit_round27.py                 # table + per-module detail + defect classes
python3 scripts/audit_round27.py --quiet         # table only
python3 scripts/audit_round27.py --json          # machine readable (sorted keys)
python3 scripts/audit_round27.py --strict        # exit 1 if any defect (watchdog mode)
python3 scripts/audit_round27.py --self-test     # 32 assertions
python3 scripts/audit_round27.py --static-write-check   # AST: this file cannot write
python3 scripts/audit_round27.py --readonly-check       # AST proof + before/after byte probe
python3 scripts/audit_round27.py --crlf-census          # every .lean in the tree
python3 scripts/audit_round27.py --crlf-control         # raw vs LF parse, CRLF lanes
```

Discovery is by **glob**, so a lane that lands late is audited with no edit to the script. At
snapshot time all eleven lane globs resolve: `S90`, `S91`, `S92`, `S93`, `Round136`,
`Round137`, `A293`, `A294`, `B148`, `B149`, `CaseI91`.

Determinism: two consecutive `--json` runs are byte-identical, two text runs likewise (the
script prints no clock, only file content). A *different* hash five minutes later is a
different input byte, not a different parser — which is exactly why an audit must be
re-runnable, and why the live edits below appear as moving rows rather than as invisible drift.

### 1.1 Parsing decisions (the reason the numbers can be quoted)

1. **Offset- and line-preserving CRLF handling.** Raw bytes are decoded, then `\r` is replaced
   by a **space** before any regex runs: offsets stay valid (every reported line number is the
   true line number), line counts stay valid, and no regex can see a stray `\r`. This is audit
   F15's bug 1, which once produced 69 phantom dangling `#print axioms` targets.
2. **One pass, two views.** `strip_source()` blanks nested `/- … -/` (covering `/-!` and
   `/--`), `--` to end of line, double-quoted strings with escapes, and char literals, while
   recording a per-character kind (`code` / `line` / `block` / `string` / `char`). Every count
   comes from the blanked view; `forbidden_source` hits are classified against the kind map at
   the exact offset. One parser, so no second-classifier drift.
3. **Print targets are resolved to declarations**, full name then short name, then bucketed by
   declaration kind. A `def` gets its own bucket and is **never** added to the theorem
   numerator or denominator.
4. **Gate logs are joined the way Lean prints them.** A long axiom list wraps (`[propext,` /
   ` Classical.choice,` / ` Quot.sound]`); a per-line read undercounts those rows. The tool's
   first version did exactly that and reported a phantom 4-row gap on `Round136` (§7.5).
5. **A `.summary` without `EXIT=` is UNVERIFIED** and none of its other fields are trusted — it
   may be a truncated write. A missing summary plus a log full of `error:` lines is `FAIL*`:
   the bytes are direct evidence and "unverified" must not launder a failure. A missing summary
   with a clean log is `UNVERIFIED`, never PASS.
6. **Axiom rows are taken from the summary when it exists, otherwise from the log.** With no
   summary, the log is the only witness — and it is the *only* witness that can carry
   `sorryAx` after error recovery (§3.8).
7. **A report owns exactly one module** (most-mentioned stem; a document naming more than three
   lane modules is a digest and is skipped). Attributing every "N theorems" line in a digest to
   every module it names is how an audit invents defects — `ROUND26_P1.md` mentions
   `S87`/`S86` while claiming `S90`'s numbers, and `F8_ROUND27.md` says `VERDICT=pass` about its
   own BFS while `CaseI91` does not compile. `AUDIT_ROUND*.md` is excluded outright, because an
   audit that reads its own report back generates its own defects (§7.5).

---

## 2. Master table — 11 modules matching the round-27 globs

`print(grep/parsed/dist/pr)` = literal `grep -c '#print axioms'` lines → directives parsed from
code → distinct targets → those that are `theorem`/`lemma`. `defProp(def/abbr,pr)` = `def` with
`Prop` result / `abbrev` with `Prop` result / how many are printed. `sorryAx(src/gate)` =
occurrences in source code / gate rows carrying `sorryAx`. `forbidden(code/prose)` = token hits
in code / in comments.

| module | thm(pub) | print(grep/parsed/dist/pr) | printed/total | defProp(def/abbr,pr) | sorryAx(src/gate) | forbidden(code/prose) | EXIT | err/mem | wall | md5 | status |
| :--- | ---: | :-: | ---: | :-: | :-: | :-: | :-: | :-: | --: | :--- | :--- |
| `A293WidthTenCutClassification` | 23 (23) | 23/23/23/23 | **23/23** | 0/1 (0) | 0/0 | 0/4 | 0 | 0/0 | 0 s | `ede5543d` match | **PASS** |
| `A294BlockAppendCertificate` | 22 (22) | 23/22/22/22 | **22/22** | 1/0 (0) | 0/**0** | 0/5 | — | 0/0 | — | no record | **UNVERIFIED** (22 log rows, no summary) |
| `B148PortVoltageLowerBound` | 22 (22) | 23/22/22/22 | **22/22** | 1/2 (0) | 0/0 | 0/4 | 0 | 0/0 | 6 s | `713c0a9a` match | **PASS** |
| `B149PvUpToWordDescent` | 8 (8) | 9/8/8/8 | **8/8** | 0/0 (0) | 0/0 | 0/4 | — | 0/0 | — | no record | **UNVERIFIED** (8 log rows, no summary) |
| `CaseI91SeventeenthFamilyClasses` | 71 (71) | 0/0/0/0 | **0/71** | 0/0 (0) | 0/0 | 0/0 | **1** | **101/100** | 13 s | **DRIFT** `0b34fae7`→`5cb9c444` | **FAIL** |
| `Round136RankOneUnconditional` | 12 (12) | 13/12/12/12 | **12/12** | 2/0 (0) | 0/0 | 0/4 | 0 | 0/0 | 5 s | `f54082e7` match | **PASS** |
| `Round137RankUsedWordDescent` | 15 (15) | 16/15/15/15 | **15/15** | 2/0 (0) | 0/**5** | 0/4 | — | 0/0 | — | no record | **UNVERIFIED** (`.lean.log` 0 B) |
| `S90PrunedEnvelopeKernelSlice` | 100 (100) | 101/100/100/100 | **100/100** | 2/0 (0) | 0/0 | 0/4 | 0 | 0/0 | **332 s** | `d59b84bf` match | **PASS** |
| `S91SeamFluxContradiction` | 5 (5) | 7/6/6/**5** | **5/5** | 1/0 (**1**) | 0/0 | 0/1 | 0 | 0/0 | 1 s | `dc66ace4` match | **PASS*** (a `def` printed) |
| `S92SeamCountingLawSharp` | 16 (**11**) | 12/12/12/**11** | **11/16** = 69 % | 1/0 (**1**) | 0/0 | 0/4 | 0 | 0/0 | 0 s | `b9050fb9` match | **PASS*** (coverage) |
| `S93PrunedEnvelopeKernelSliceP24` | 63 (63) | 63/63/63/63 | **63/63** | 2/0 (0) | 0/0 | 0/4 | — | 0/0 | — | no record | **UNVERIFIED** (no log, no summary) |
| **total** | **357** | **290/283/283/281** | **281/357 = 79 %** | **12/3 (2)** | **0 / 0\u2020** | **0 / 38** | 5×`0`, 1×`1` | 101/100 | | **1 drift** | 5 PASS, 1 PASS*, 1 FAIL, 4 UNVERIFIED |

`†` at verdict time. Five `sorryAx` gate rows existed in `Round137`'s log at 03:03 and one in
`A294`'s at 03:00; both lanes had repaired their files by 03:04 and the logs were overwritten
(§3.8). The columns record the bytes on disk at verdict time; the observations are recorded
below, because a defect that disappears without a failing gate can come back.

Reading the totals honestly:

* **`grep` over-counts by 7 lines in 5 files** (`S90` 101 vs 100, `A294`/`B148` 23 vs 22,
  `Round137` 16 vs 15, `Round136` 13 vs 12, `S91` 7 vs 6) — every one is prose that *promises*
  the audit ("`#print axioms` for each theorem is at the bottom"). A `grep`-based report would
  have claimed 101 % coverage on `S90`.
* **2 printed targets are `def`s**, so 281 printed theorems of 357 declared is the only
  theorem-only number; the public-theorem ratio is 1.0 everywhere **except** `S92` (11/11
  public, 11/16 all — five `private` helpers unprinted).
* **`S90` is 100/100 printed and 0/100 axiom-free.** `PASS` on coverage says nothing about
  axioms, and the round's biggest artifact contributes no axiom-free theorem at all.
* **`Round137` is 15/15 printed and, forty minutes ago, had 5 theorems resting on `sorryAx`.**
  Coverage and correctness are different axes; §3.8 is the proof.

---

## 3. Defect classes, with counts

### 3.1 Class 1 — print coverage < 1.0 : **2**

| module | theorem coverage | public-only | unprinted theorems (by name) |
| :--- | :-: | :-: | :--- |
| `CaseI91` | **0/71** | 0/71 | all 71: `X86_eq_t1`, `X86_lowK`, `X86_r1_wide`, `X90_r2`, `X90_r3`, `c86_eq_t1`, `c86_lowK`, `c86_r1_wide`, `c90_r2`, `c90_r3`, `m86_even_mod`, and the 60 `case91_{E,N,S,W}_*` closures |
| `S92` | **11/16** | **11/11** | `blackNorthOnLayer_B1_eq_zero`, `downDepartures_even_layer`, `filter_or_length_of_disjoint`, `inDir_vertical_of_even_layer`, `outDir_down_iff_on_even` — all five `private theorem` |

Notes that stop the table from lying in either direction:

* `S92`'s five gaps are `private` helpers. Lean resolves `#print axioms <name>` inside the
  declaring file, so they *could* be printed; **no module in this repository ever prints a
  `private` name** (0 gate rows matching `'_private.` across all round-2x logs), and I did not
  test it, because this lane may not run Lean. Honest statement: public coverage 11/11 = 1.0,
  all-declaration coverage 11/16 = 0.69 — and `ROUND26_P3.md` quotes the first while writing
  "全部打印" (all printed), which is false for the file as a whole.
* `Round137` **was** a class-1 hit (14/15, `r137_exists_two_of_two_le_length` unprinted) at
  03:00; its lane added the missing print by 03:04 (16 raw → 15 parsed → 15 printed → 15/15).
  The gap closed because the audit printed the *name*, not the count (§6.1).
* `S90`'s 101st `grep` hit is prose at line 66; its 100 directives are 100 theorems.

### 3.2 Class 2 — `def … : Prop` inside a `printed/total` figure : **2**

| module | report:line | the claim | the arithmetic |
| :--- | :--- | :--- | :--- |
| `S91` | `ROUND26_P2.md:44` | ``## Axiom audit (printed/total = 6/6)`` | the file has **5 theorems + 1 `def : Prop`** and 6 directives; the `def` (`s91_residual_word_open`) occupies **both** numerator and denominator. Theorem coverage is 5/5. Line 46 discloses "(5 theorems + 1 open def)", so only the headline ratio is inflated. |
| `S92` | `ROUND26_P3.md:41` | ``**printed/total**：`12 / 12`（11 条 `theorem` + 1 条 `def : Prop` …）`` | the file has **16 theorems + 1 `def`**; 12 directives = 11 printed theorems + 1 printed `def`. The `def` is in both slots, and "11 条 theorem" silently means "11 **public** theorems" — five `private` theorems exist and are unprinted. |

Everywhere else the `def` obligations are inventoried **separately and never as theorems** —
that part the lanes did well:

| module | `def … : Prop` obligations | printed? | `abbrev … : Prop` |
| :--- | :--- | :-: | :--- |
| `A293` | — | — | `n10CutVerdict` (discharged by certificate) |
| `A294` | `NoCutBelow` | no | — |
| `B148` | `b148_wrapping_run_word_open` | no | `StepDescent`, `StrictRun` |
| `Round136` | `r136_rank_one_envelope_unconditional_open`, `r136_unicyclic_revisit_le_one_open` | no | — |
| `Round137` | `r137_rank_one_envelope_unconditional_open`, `r137_unicyclic_revisit_le_one_open` | no | — |
| `S90` | `s90_complete_22`, `s90_no_consistent_word_22` | no | — |
| `S91` | `s91_residual_word_open` | **yes** | — |
| `S92` | `s92_seam_unconditional_open` | **yes** | — |
| `S93` | `s93_complete_24`, `s93_no_consistent_word_24` | no | — |
| `B149`, `CaseI91` | none | — | — |
| **total** | **12 `def` + 3 `abbrev`** | **2 printed** | **3** |

The damage a def-as-theorem substitution actually does is in the **axiom-free** count: `S91`'s
gate emits 2 "does not depend on any axioms" rows, one of which is the `def`. `S91` contributes
**1** axiom-free theorem, not 2. Round-wide: `A293` 10/23, `Round136` 3/12, `S91` 2/6 (**1
theorem + 1 def**), `B148` 1/22, `S92` 1/12, `S90` **0/100**. `A294`, `B149`, `Round137`, `S93`
have no summary, so their axiom rows are logged but ungated.

### 3.3 Class 3 — md5 drift between `.summary` and the file : **1**

| module | `.summary` | file now | verdict |
| :--- | :--- | :--- | :--- |
| `CaseI91` | `md5_before=0b34fae7 md5_after=0b34fae7 stable=yes`, written 02:49 against 2 883 lines | `5cb9c444…`, 2 721 lines, 191 315 B, still moving | **DRIFT** |

`stable=yes` proves only that the build did not write the source during its own 13 s window. It
proves nothing about the bytes on disk at audit time. The repair lane has rewritten the file at
least **five** times since that summary was written (`0b34fae7` → `8310b569` → `06588bd3` →
`5cb9c444` → …), so the only gate that ever saw a byte of this module saw a file that no longer
exists. This is the drift class in the wild.

### 3.4 Class 4 — `.summary` without `EXIT=` (absent / unfinished gate) : **4**

| module | `.summary` | `.lean.log` | what the bytes say |
| :--- | :--- | :--- | :--- |
| `A294BlockAppendCertificate` | none | 1 694 B, 22 rows, 0 errors, `.olean` 390 352 B | compiles and prints all 22 theorems — but no gate wrote a summary, so the row is UNVERIFIED. (At 03:00 this log had a `rewrite` error and a `sorryAx` row; §3.8.) |
| `B149PvUpToWordDescent` | none | 803 B, 8 rows, 0 errors, `.olean` 69 216 B | compiles, coverage 8/8, `ROUND27_P6.md` claims `EXIT=0` — but no summary exists. A lane's self-gate is not the gate. |
| `Round137RankUsedWordDescent` | none | **0 bytes** (+ a 61 B `.time.log` containing `/usr/bin/time: 没有那个文件或目录`), `.olean` 353 952 B | the newest `.olean` says it compiles, the newest log says nothing, and the *previous* log (03:03) carried both an `error:` and five `sorryAx` rows. Two attempts, zero summaries, zero verdicts. |
| `S93PrunedEnvelopeKernelSliceP24` | none | none, `.olean` 2 455 128 B (03:03) | 63 theorems, 63 prints, 2 235 lines; an `.olean` exists, no log, no summary. Nothing in the round's record can be joined to it. |

A summary that exists is not a summary that finished; a report that says `EXIT=0` is not a
gate; and a `.lean.log` opened with `>` is not a record, because every retry erases the
previous attempt.

### 3.5 Class 5 — module failed the gate, report claiming PASS : **0**

No report claims a gate PASS for a failed module. `CaseI91` has **no report of its own**;
`Round137` and `S93` likewise (the tool prints this list separately: *"modules with no report of
their own"*). Two near-misses are recorded because they are how a human gets misled without any
line being false:

* `F8_ROUND27.md` (03:0x) ends `F8-27: VERDICT=pass … VERDICT=pass`, but every PASS there is
  about F8's own reachability census, not about `CaseI91`'s kernel gate — the module still has
  no `.olean`. A reader scanning for "pass" near "CaseI91" draws the wrong conclusion; the tool
  refuses to, because it counts a PASS line only if the line also carries a gate word (`EXIT`,
  `gate`, `printed`, `compiles`, `errors`).
* `ROUND27_P6.md` claims `EXIT=0` / 8-8 for `B149` with no `.summary` behind it, and
  `ROUND27_P5.md:90` claims `printed/total = 15/15` for `Round137` with no `.summary` behind it
  either. Both are class-4 rows, not class 5, and the distinction matters: the claims are
  consistent with the bytes (the parser measures exactly 15/15 theorems), but neither is
  *backed* — no gate wrote a verdict for either module, and `Round137`'s own log is 0 bytes.
  A report that happens to be right is still not a gate.

### 3.6 Class 6 — CRLF or BOM bytes : **0** in the eleven modules

Census (`--crlf-census`, excluding generated `SingleBlack*` and the quarantine):

```
6399 .lean files, 69 with CRLF line-ends, 72 436 CRLF ends total, 0 lone CR, 0 BOM
round-27 lane dirs: persist-a-width 1/87, persist-b 4/62, persist-bprime 2/110,
                    persist-c 14/118, persist-d 14/172 (old S42/S43/Structural* files)
```

All eleven audited modules are pure LF with no BOM. The hazard remains in old files
(`A219Parity` 607 CRLF ends, `S42`–`S45`, `Structural36Q3` 3 334, `Structural38Q5A` 5 387), and
the F15 guard is a *measured* control: 35 CRLF lane sources parsed raw and LF-normalised,
**0 disagreements** (§7.4).

### 3.7 Class 7 — `-M1536` cap hits : **1 module, 100 lines**

| module | `excessive memory consumption` | `error:` lines | `maxErrors` abort |
| :--- | :-: | :-: | :--- |
| `CaseI91` | **100** | **101** | `maximum number of errors (100; from option maxErrors) reached, exiting` at l.366 |

Cap hits are not "many small errors": `maxErrors` stops at 100, so the last ~2 400 lines of the
2 883-line file were **never elaborated**. `EXIT=1` with 101 cap hits and `EXIT=1` with one
`No goals to be solved` (`Round137`, 03:00) are different animals needing different remedies —
one a proof restructure (the `simp [X86]` defeq explosion), the other a tactic-block fix.

### 3.8 Class 8 — a gate row carrying `sorryAx` : **0 at verdict time; 2 observations, both real**

This class is **not in the round's list of seven**. The audit adds it because it is the one
failure mode a source grep structurally cannot see: a tactic block that fails elaborates, and
Lean 4 *recovers* it with `sorryAx`. The source contains no `sorry`, `forbidden_source` stays 0,
coverage stays 100 %, and the module looks clean — while the gate's own `#print axioms` row
records the truth.

Observed twice in four minutes, both times in a log the lane then overwrote:

| time | module | evidence (verbatim from the `.lean.log`) |
| --- | --- | --- |
| 03:00 | `A294` | `A294BlockAppendCertificate.lean:103:10: error: Tactic \`rewrite\` failed: Did not find an occurrence of the pattern concatAll (t ++ l₂)` and `'LangtonsAnt.A294.concatAll_append' depends on axioms: [propext, sorryAx]` |
| 03:03 | `Round137` | `Round137RankUsedWordDescent.lean:169:4: error: No goals to be solved` and **five** rows: `r137_same_pos_even_sep`, `r137_same_arc_even_sep`, `r137_edge_revisit_even_sep`, `r137_counterexample_repeat_arc_even_sep`, `r137_rank_one_word_master` — each `depends on axioms: [propext, sorryAx, …]` |
| 03:04 | both | repaired: `A294.concatAll_append` now `[propext]`, `Round137`'s log is 0 B, `.olean` 353 952 B, and its coverage rose to 15/15 |

So the mechanism works — the gate's axiom audit *does* catch a silent `sorry`, and a lane that
reads its own output fixes it. The defect is that **nothing fails on it**: `forbidden_source`
counts 0, `EXIT` is absent or 0, coverage is 100 %, and in `Round137`'s case the failing
declaration `r137_rank_one_word_master` is the module's headline theorem. Both observations are
excluded from the verdict because at 03:05 they are no longer reproducible from a byte on disk —
and that is itself the finding: the evidence lives in a file the next attempt truncates.

---

## 4. Per-module findings

### 4.1 `S90PrunedEnvelopeKernelSlice` — PASS, 100/100, 0 axiom-free
2 810 lines, 100 theorems, 100 distinct prints, 2 `def : Prop` unprinted and disclosed OPEN,
0 code forbidden hits (4 prose tokens, l.64–65), md5 `d59b84bf…` matches, 332 s wall, 7 189 B
log / 100 rows, **0/100 axiom-free**. `ROUND26_P1.md`'s "100 theorems, 2 open `def`, printed/total
100/100" survives the byte test without a caveat — the only report this round that does. Its
1.41 GB peak is the closest thing to a cap hit without being one.

### 4.2 `A294BlockAppendCertificate` — UNVERIFIED, 22/22 printed, one silent `sorry` repaired
344 lines, 22 theorems, 22 distinct prints, 1 `def : Prop` (`NoCutBelow`, unprinted → an open
obligation the report has not accounted for), 0 code forbidden hits (5 prose tokens on 4 lines,
l.13–15 and l.319), no `.olean` at 03:01 then 390 352 B at 03:04, no `.summary` ever. At 03:00
its log showed `concatAll_append` **failing its `rw [ih]` and being recovered with `sorryAx`**
(§3.8) — the very statement the lane was commissioned for. By 03:04 it is `[propext]`. Print
coverage was 22/22 the whole time, which is the trap: **coverage is not correctness**.

### 4.3 `S91SeamFluxContradiction` — PASS, 5/5 theorems, 1 `def` printed
250 lines, 5 theorems, 6 directives (5 theorems + `def s91_residual_word_open`), 0 code
forbidden hits (1 prose token, l.83), md5 matches, 1 s. The gate's 2 axiom-free rows are 1
theorem + 1 `def`; the report's `6/6` merges them (§3.2). The substance is honest: the dead route
is stated as a theorem, not as prose.

### 4.4 `S92SeamCountingLawSharp` — PASS with a real coverage hole, 11/16
401 lines, **16 theorems (11 public + 5 private)**, 12 directives = 11 theorems + 1 `def`,
**11/16 = 69 %**, 0 code forbidden hits (4 prose tokens, l.11–13), md5 matches, 0 s, 1 axiom-free
theorem (`s92_arithmetic_witnesses`). The five unprinted helpers are the whole `inDir`/
`downDepartures` support layer, so the counting law rests on lemmas the gate never looked at.
`ROUND26_P3.md` says `12 / 12` and also "未把任何 `def : Prop` 计账定义冒充定理" — intention
right, arithmetic wrong.

### 4.5 `Round137RankUsedWordDescent` — UNVERIFIED, coverage repaired, gate absent
18 752 B, 416 lines at verdict time (422 → 419 → 416; it is still being edited), 15 theorems,
16 raw print lines → 15 parsed → **15/15** (it started at 14/15 at 03:00), 2 `def : Prop`
unprinted, 0 code forbidden hits, `.olean` 353 952 B, a 0-byte `.lean.log` and a 61 B
`.time.log` that only records a missing `/usr/bin/time`, and **no `.summary`**. `ROUND27_P5.md`
claims 15/15 and `EXIT=0`; the coverage claim is true on the bytes, the `EXIT` claim has nothing
behind it. The 8-error log from 02:59 and the `sorryAx` log from 03:03 are both gone. Three
states of one module in six minutes, and not one of them produced a summary — this is the module
that most needs the mandatory-`EXIT=` rule.

### 4.6 `A293WidthTenCutClassification` — PASS, 23/23, the cleanest gate of the round
330 lines, 23 theorems, 23 prints, no `def : Prop` (only `abbrev n10CutVerdict`, discharged by
certificate plus an independently proved `List.all` lift), 0 code forbidden (4 prose, l.43–45),
md5 matches, **10/23 axiom-free** (4 numeral witnesses, 4 existential witnesses, the `decide`
certificate, `cutAtM_false_of_cutFree`). `ROUND26_P5.md` 23/23 verified. It claims "0
`Classical.choice`" in prose and the gate rows confirm **0/23** — rare enough to record.

### 4.7 `B148PortVoltageLowerBound` — PASS, 22/22
403 lines, 22 theorems, 22 prints (grep 23 = 1 prose line), 1 `def : Prop`
(`b148_wrapping_run_word_open`, unprinted, OPEN) + 2 `abbrev : Prop`, 0 code forbidden (4 prose,
l.62–64), md5 matches, 6 s, 1/22 axiom-free (`descent_numeral_witness`). 2 theorems carry
`Classical.choice` in their rows; no prose contradiction.

### 4.8 `Round136RankOneUnconditional` — PASS, 12/12, and the log wraps 4 rows
346 lines, 12 theorems, 12 prints (grep 13 = prose at l.73), 2 `def : Prop` unprinted, 0 code
forbidden (4 prose, l.68–69), md5 matches, 5 s, 3/12 axiom-free. The log is 1 283 B with **4
axiom lists wrapped over three lines each**; a per-line reader sees 8 rows and reports a false
"summary has rows the log lacks" defect. The summary (1 520 B) is right: 12 rows. Best example of
why rows must be joined before anything is accused (§7.5).

### 4.9 `B149PvUpToWordDescent` — UNVERIFIED, 8/8 on the bytes
178 lines, 8 theorems, 8 prints, no `def : Prop`, 0 code forbidden (4 prose, l.50–52), `.olean`
69 216 B, log 803 B / 8 rows / 0 errors, **no `.summary`**. `ROUND27_P6.md` claims `EXIT=0`, md5
stable, 8/8 — all consistent with the bytes, but the missing summary means this lane cannot close
the row. One line of gate output would fix it.

### 4.10 `S93PrunedEnvelopeKernelSliceP24` — UNVERIFIED, 63/63, an `.olean` and nothing else
2 235 lines, 63 theorems, 63 distinct prints, 2 `def : Prop` (`s93_complete_24`,
`s93_no_consistent_word_24`), 0 code forbidden (4 prose, l.44–46), `.olean` 2 455 128 B at 03:03,
**no log, no summary**. Coverage is 100 % on paper and the kernel did check *something*; which
bytes it checked is unrecorded, and there is no `EXIT=` to join to. It is the round's largest
kernel artifact and the one where a `maxErrors` truncation would be least visible.

### 4.11 `CaseI91SeventeenthFamilyClasses` — FAIL, drift live, final state in §5
At snapshot: 2 721 lines, 191 315 B, **71 theorems, 0 prints → 0/71**, 0 `def : Prop`, 0 code
forbidden hits, `EXIT=1` (from a summary written against a different file), **101 errors / 100
cap hits / `maxErrors` abort**, md5 `5cb9c444…` vs summary `0b34fae7` (**drift**), no `.olean`,
no report.

---

## 5. `CaseI91` — final state at the end of this lane

Read at **03:05:01**, after the rest of this report was written, as the brief requires:

| property | value |
| :--- | :--- |
| path | `scratch-codex/persist-d/CaseI91SeventeenthFamilyClasses.lean` |
| md5 | **`5cb9c444a7ddf7957497d6e753699135`** (gate summary recorded `0b34fae7`) |
| size | 191 315 B, **2 721 lines** (2 883 when the only gate ran) |
| `theorem` declarations | **71** |
| `#print axioms` lines | **0** → print coverage **0/71** |
| `def … : Prop` | 0 |
| `sorryAx` / `native_decide` / custom `axiom` in source | 0 / 0 / 0 |
| forbidden tokens in code | **0** (no comment mentions either) |
| `.olean` | **absent** |
| gate artifacts | the 02:49 pair only: `.summary` `EXIT=1`, 101 `error:` lines, 100 `(kernel) excessive memory consumption`, `maxErrors` abort at l.366, `theorems_declared=71`, `prints=0`, `md5_before=md5_after=0b34fae7` |
| failing declarations still present | `X86_lowK`, `X90_r2`, `X90_r3`, `case91_W_b2_A`, … (all 71 names present) |

**Verdict: FAIL, unchanged, and the gate on disk has never seen the current bytes.** The repair
lane has rewritten the file four times (`0b34fae7` → `8310b569` → `06588bd3` → `5cb9c444`) and
**added zero `#print axioms` lines in any of them**. That is the single most concerning fact in
this audit: the module's 71 closures are being restructured with no gate evidence at all, and in
the same five minutes two *other* modules silently acquired `sorryAx` rows from exactly this kind
of error recovery (§3.8). A repaired proof and a `sorry`-recovered proof are textually
indistinguishable without `#print axioms`.

What would move this row from FAIL to PASS, mechanically: a `.summary` whose `EXIT=0`,
`md5_after` equals `5cb9c444…` (or a later md5), `errors=0`, `memcap=0`, and a
`--- #print axioms ---` block with **71 distinct rows, none containing `sorryAx`**.

---

## 6. Which of these a stricter gate would have caught, and the one-line check each needs

Printed verbatim by `python3 scripts/audit_round27.py` (its `RECOMMENDED` table), because a
recommendation the tool does not implement is a wish:

| # | caught defect | the one-line check |
| :-: | :--- | :--- |
| 1 | printed/total < 1.0 (`CaseI91` 0/71, `S92` 11/16; `Round137` 14/15 until 03:04) | compute `printed_theorems = \|{theorem,lemma} ∩ {resolved print targets}\|` and fail unless `printed_theorems == theorems`; print the missing **names**, never the count |
| 2 | `def : Prop` inside a printed/total figure (`S91` 6/6, `S92` 12/12) | resolve every print target to its declaration kind and put `defs_prop_printed` in its own column, never in the numerator or the denominator |
| 3 | md5 drift (`CaseI91`, 4 rewrites deep) | `md5sum` the file **at verdict time** and compare with `md5_after=`; `stable=yes` proves only that the build did not write the source |
| 4 | `.summary` without `EXIT=` (`A294`, `B149`, `Round137`, `S93`) | require the literal token `^EXIT=[0-9]+$`; if absent, re-gate and refuse to print a verdict from the lane's own report |
| 5 | failed gate + report claiming PASS (0 counted, 2 near-misses) | join every report to its module's `.summary` `EXIT=`/`errors=`; a PASS claim with no gate line behind it is a defect, and a PASS line must contain a gate word to count at all |
| 6 | CRLF/BOM (0 in the eleven modules, 69 files tree-wide) | `grep -c $'\r'` and `head -c3 \| xxd` per `.lean`, normalise on **read**, never by rewriting the file |
| 7 | `-M1536` cap hits (`CaseI91` 100) | count `excessive memory consumption` as its own class and fail on nonzero, because `maxErrors` truncates at 100 and the tail is then never checked |
| 8 | gate row carrying `sorryAx` (`A294` 1 row, `Round137` 5 rows) | fail on any row matching `depends on axioms: \[.*sorryAx.*\]`, because a failed tactic block is *recovered* with `sorryAx` and no `grep sorry` over the source can ever see it |

Three more, which are not defect classes but the checks this audit had to add **to avoid
inventing defects** — the same standard applies to the gate:

| # | would-be false defect | the check |
| :-: | :--- | :--- |
| 9 | "summary has rows the log lacks" on `Round136` | join wrapped axiom lists before counting log rows (Lean prints `[propext,` / ` Classical.choice,` / ` Quot.sound]` across three lines) |
| 10 | `ROUND26_P1.md`'s "100 theorems" attributed to `S86`; `F8_ROUND27.md`'s `VERDICT=pass` attributed to `CaseI91`; this audit's own prose read back as a lane claim | a report owns exactly one module (most-mentioned stem, ≤3 lane modules, `AUDIT_ROUND*` excluded); never scan every line of a digest into every module's sheet |
| 11 | `A293`'s `n10CutVerdict` read as an open `def : Prop` obligation | keep declaration kind on the `Prop`-valued inventory: `def` and `abbrev` are different objects and only `def` is an obligation |

And the two rules the campaign wrote down last round, now measured rather than asserted:

* **`EXIT=0` is one third of a gate.** `S90` is the proof of the other two thirds: 100/100
  printed, 0/100 axiom-free.
* **`stable=yes` and `forbidden_source=0` are not evidence of anything.** `CaseI91` had both,
  zero `sorry`, zero `axiom`, 71 theorems — and failed 101 times at the kernel cap, then drifted.
  `A294` and `Round137` both have zero `sorry` and zero `forbidden_source`, and both had
  `sorryAx` rows within the same five minutes.

---

## 7. Controls (why the numbers above can be quoted back at me)

### 7.1 The tool cannot write: proved from its own AST, not promised in prose

```
$ python3 scripts/audit_round27.py --static-write-check
static write audit of scripts/audit_round27.py
  open() sites:        4
  non-read-mode opens: 0
  write-capable calls: 0
STATIC_WRITE_OK
$ python3 scripts/audit_round27.py --readonly-check
static write audit: 4 open() site(s), 0 non-read-mode, 0 write-capable call(s)
dynamic probe: 51 input files (modules, summaries, logs, reports)
  size+mtime_ns+md5 compared before/after the full analysis
READONLY_OK
```

The dynamic probe can be crossed by a live lane rewriting a file mid-run (it happened four times
during this lane's work, on `Round137`, `A294`, `S93` and `CaseI91`), so the **static** audit is
what makes the claim, and it is mechanical: every `open()` in this file is read-mode, and there
is no `os.remove`, `os.rename`, `os.replace`, `shutil.*`, `subprocess.*` or bare `.write()` on
anything but `sys.stdout`/`sys.stderr`. `str.replace` is not `os.replace` — the first version of
this checker flagged 9 false positives by matching bare attribute names, which is the same
mistake as a raw `forbidden_source` grep. The self-test's CRLF/BOM fixture is built **in
memory**, so the test suite writes nothing anywhere either.

### 7.2 Self-tests: 32 assertions, every invocation

`strip` (nested block/line/docstring/string/char; prose tokens never counted), `crlf` (2 CRLF
ends + BOM, offsets preserved, a decl parsed through `\r\n`), `print` (duplicates collapsed, line
numbers true), `decl` (4 theorems, `def : Prop`, `Nat → Prop` with a binder colon not mistaken for
the result colon, `Nat` cannot be a Prop result), `forbidden` (prose vs code at the exact line),
`summary` (both formats: the round-26 `EXIT=0 … md5_before=` form and the CaseI91
`EXIT=1 … theorems_declared=71` form), `log` (error/cap/maxErrors counters and **wrapped axiom
lists joined**), `claims` (`def` inside a ratio flagged, public-only count flagged, an honest
100/100 not flagged).

### 7.3 The gate's own output as an oracle — 9/9 agreements

For every module whose log reached its print block, the tool's parsed directive count equals the
number of result rows Lean itself emitted:

| module | parsed directives | gate result rows |
| :--- | :-: | :-: |
| `S90` | 100 | 100 |
| `S91` | 6 | 6 |
| `S92` | 12 | 12 |
| `A293` | 23 | 23 |
| `A294` | 22 | 22 |
| `B148` | 22 | 22 |
| `Round136` | 12 | 12 |
| `Round137` | 15 | 14 → 15 (after the 03:04 re-gate) |
| `B149` | 8 | 8 (no summary — §3.4) |
| `CaseI91` | 0 | 0 (aborted before the print block: consistent by absence) |

This is the strongest check available on the coverage side: Lean emitted one row per directive
and the parser recovered exactly that set.

### 7.4 Live CRLF control: 35 files, 0 disagreements

Every CRLF lane source is parsed twice — raw and with `\r` blanked — and the counts must agree:
print directives, distinct targets, theorems, `def : Prop`, code forbidden hits.
`files=35 disagreements=0`, including `Structural38Q5A.lean` (5 387 CRLF ends, 110 theorems) and
`r69_rank_theta.lean` (499 CRLF ends, 24 theorems, 0 prints). The F15 bug is therefore not
merely avoided by construction, it is measured.

### 7.5 Three controls that failed, recorded instead of smoothed

1. An earlier version reported a **4-row source/gate gap on `Round136`**. The module was right,
   the log was right, the reader was wrong: Lean wraps `[propext,` / ` Classical.choice,` /
   ` Quot.sound]` across three lines, and the gate's own `.summary` writer has an awk joiner for
   exactly this reason. Fixed in `gate_rows()` with a regression assertion (item 9).
2. An earlier version attributed `ROUND26_P1.md`'s "100 theorems" to `S86`, `F8_ROUND27.md`'s
   `VERDICT=pass` to `CaseI91`, and — worst — **its own report's prose back to `A294`**, giving
   12 phantom class-5 defects. Fixed by the one-report-one-owner rule, a gate-word requirement
   and excluding `AUDIT_ROUND*` (items 10–11). An audit that reads itself is a feedback loop.
3. An earlier version believed `forbidden_source: code=0` meant "no `sorry` anywhere", which is
   false the moment a failed tactic block is recovered. Hence class 8 and the `sorryAx(gate)`
   column.

---

## 8. Standing hazards in the gate machinery (not in the modules)

1. **`forbidden_source=N` is a false-positive generator, and anti-correlated.** It is a raw
   `grep -c` on the *unstripped* file. Measured this round: `A293` summary 2 vs real code **0**
   (4 prose tokens on 2 lines, l.43–45); `B148` 2 vs 0 (l.62–64); `Round136` 1 vs 0 (l.68–69);
   `S90` 1 vs 0 (l.64–65); `S92` 2 vs 0 (l.11–13); `A294` 0 vs 0 (5 prose tokens its pattern
   misses); `S91` 0 vs 0 (1 prose token missed). Total **8 counted, 0 real**.
2. **Gate evidence is not append-only.** `.lean.log` is opened `>` per attempt, so a retry
   erases the previous run: `A294`'s `sorryAx` proof survived ~4 minutes, `Round137`'s got the
   same treatment twice. An auditor that reads only the current bytes reports "unverified" for a
   module that demonstrably failed. Append, or keep timestamped logs; the
   `research/gate-logs-…-roundNN/` directories do this and are the one place where a defect
   cannot disappear.
3. **Two gate formats, one round.** The CaseI91 gate writes `theorems_declared=71 defs_prop=0
   prints=0`; `gate_md5_stable.sh` writes none of those. This audit therefore recomputes every
   counter from the source and only *cross-checks* the summary (they agree: 71 = 71).
4. **`maxErrors` hides the tail.** 100 cap hits plus a `maxErrors` abort means lines 367+ of the
   2 883-line `CaseI91` were never elaborated; "EXIT=1, 101 errors" says nothing about whether
   the rest of the file compiles.
5. **A `.olean` is not a gate.** `A294`, `Round137` and `S93` all have one and none has a
   summary; `CaseI91` has none and 71 theorems. The only joinable object is
   (source md5, EXIT, coverage, axiom rows) from one run.

---

## 9. Snapshot summary

* 11 modules matched the globs: **5 PASS, 1 PASS\*, 1 FAIL, 4 UNVERIFIED**, 1 md5 drift.
* **10 defects**: coverage 2, def-in-ratio 2, md5 drift 1, unfinished/absent gate 4,
  PASS-over-fail 0, CRLF/BOM 0, memory-cap 1. Plus **class 8: 0 at verdict time, 2 real
  observations in the previous ten minutes, both repaired by their lanes** (§3.8).
* 2 printed targets are `def`s; 12 `def : Prop` + 3 `abbrev : Prop` obligations exist and must
  never be counted as theorems; `S90` is 100/100 printed and 0/100 axiom-free; `CaseI91` is
  0/71 printed with 71 theorems and four rewrites.
* Four gate lines the round does not have: a **mandatory** `EXIT=` token, an `md5sum` at verdict
  time, a theorem-only coverage computation that resolves declaration kinds, and a cap-hit
  counter plus a `sorryAx`-row check that are never merged into `errors`.

---

## 10. What moved while this lane ran (evidence for hazard §8.2)

Every row below was measured by this same script; the audit's job is to make the churn visible,
not to pick the reading that flatters the round.

| module | 02:5x | 03:00 | 03:03 | 03:05 (verdict) |
| :--- | :--- | :--- | :--- | :--- |
| `S93` | landed 02:57, no `.olean` | 63/63 printed | `.olean` 2 455 128 B | `.olean`, no log, no summary |
| `Round137` | landed 02:58 | 8-error log, 14/15 | `sorryAx` ×5, 1 error | 15/15, `.olean`, 0-byte log, no summary |
| `A294` | landed 03:00 | `rewrite` error + `sorryAx` | log truncated to 0 B | 22/22, `[propext]`, `.olean`, log 22 rows, no summary |
| `CaseI91` | `0b34fae7`, 2 883 lines | `8310b569` | `06588bd3`, 2 683 lines | `5cb9c444`, 2 721 lines, 0 prints |

AUDIT_VERDICT=10 defects
