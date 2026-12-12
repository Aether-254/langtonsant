# Post-v2.1 additions ledger — modules created after Audit v2.1

**Snapshot**: `2026-12-09T16:16:18+0800` (host clock, `+0800`), taken by Wave30-09.
**Scope**: the frontier modules created *after* the frozen **Audit v2.1** set, across all four fronts.
**Read-only**: no `.lean` file was edited, no `lake build` was run, `SingleBlackEarly` / `SingleBlackFull`
were not touched. Every number in §4 comes from a single pass of the command in §2.1, so the table is
internally consistent even though these directories are being written to concurrently (§5-F7).

> **Anchor (Audit v2.1)**: 246 modules / 155,125 lines / 6,202 theorems swept / 1,528 axiom-free.
> All four are re-derived from `scratch-codex/audit-v21/audit_v21_report.json` in §1; the one place where
> they no longer match the tree on disk is documented in §6.

---

## 1. The v2.1 anchor, re-derived (not copied)

| Anchor figure | Value | Re-derived from | Check |
| :--- | ---: | :--- | :-- |
| modules audited | 246 | `len(report["checks"]["check2_axiom_sweep"]["per_module_swept"])` | equals `modules_total` |
| lines | 155,125 | `sum of report["checks"]["check4_counts"]["per_front"][f]["lines"]` over A, B, B′, C, D | equals `summary.total_lines` (both computed) |
| theorems swept | 6,202 | `sum(per_module_swept.values())` | equals `check4_counts.total_theorems` and `declaration_extraction.public_decls` |
| axiom-free decls | 1,528 | `summary.axiom_breakdown["(none)"]` | breakdown `{(none): 1528, Classical.choice: 1556, Quot.sound: 4463, propext: 4673}` |
| forbidden axioms | 0 | `summary.forbidden_axioms_found` | — |
| support modules | 9 | `len(report["support_modules"])` | 246 + 9 = 255 = `source_stability.files_hashed` |

Per-front split of the 246 (`check4_counts.per_front`): **A** 54 modules / 31,793 lines, **B** 21 / 7,624,
**B′** 64 / 39,438, **C** 49 / 24,569, **D** 58 / 51,701 → 246 / 155,125.

---

## 2. Method

### 2.1 The command that produced every number here

One `python3` pass (saved as `/tmp/gen_ledger.py`, invocation `python3 /tmp/gen_ledger.py`); it is also the
generator of §4, so table and prose cannot disagree. It executes exactly these operations per file:

```python
import json, os, re, hashlib
CX = 'scratch-codex'
v21set = set(json.load(open(CX+'/audit-v21/audit_v21_report.json'))
             ['checks']['check2_axiom_sweep']['per_module_swept'])          # the 246 audited
v22set = set(json.load(open(CX+'/audit-v22/audit_v22_report.json'))['build_order'])  # 291 frozen, run FAILED

raw        = open(path, 'rb').read()            # bytes  -> len(raw)
txt        = raw.decode('utf-8', 'replace')
lines      = len(txt.split('\n')) - (1 if txt.endswith('\n') else 0)   # == `wc -l`
code       = strip_lean(txt)                    # drop /- -/ (nested), --, and "..." literals
n_print    = len(re.findall(r'^[ \t]*#print[ \t]+axioms', code, re.M))
code_hits  = {t: code.count(t) for t in ('sorryAx', 'Lean.ofReduceBool', 'native_decide')}
raw_hits   = {t: txt.count(t)  for t in ('sorryAx', 'Lean.ofReduceBool', 'native_decide')}
decl_hits  = re.compile(r'^[ \t]*(?:private|protected|noncomputable|scoped|local|partial)?'
                        r'[ \t]*(axiom|opaque)[ \t]', re.M).finditer(code)
olean      = os.path.exists(path[:-5] + '.olean')
fresh      = os.path.getmtime(path[:-5] + '.olean') >= os.path.getmtime(path)
gated      = module_name in v21set
in_v22     = module_name in v22set
sha        = hashlib.sha256(raw).hexdigest()[:16]
```

`strip_lean` was unit-tested on five cases before use: a docstring mention of `native_decide` must yield 0,
the same token in real code must yield 1, a `--` comment mention must yield 0, a nested `/- /- -/ -/` must
yield 0, and a string literal `"native_decide"` must yield 0. It removes comments and literals while
preserving line numbers, so the reported `@L<n>` positions are true source lines.

### 2.2 Definitions of the columns

| Column | Meaning |
| :--- | :--- |
| **Bytes** | `os.path.getsize` = `len(raw)`. |
| **Lines** | `wc -l` (trailing-newline-terminated lines). Exactly one file here (`CaseI76…`) has **no** trailing newline, so its `wc -l` is one less than `len(splitlines())`. The column reports `wc -l`. |
| **`#print axioms`** | the number of `#print axioms` **directives in code** — not the number of theorems they cover, and **not** their output. No output is archived. |
| **`.olean`** | whether `<dir>/<Module>.olean` exists beside the source. These frontier modules are built in place; they are **not** in `.lake/build/lib/lean`. |
| **`.olean ≥ .lean`** | `mtime(olean) >= mtime(lean)`. An `.olean` older than its source was never observed here (the audit prechecks rebuild those), so `no` always coincides with "no olean at all". |
| **forbidden tokens in code** | `sorryAx`, `Lean.ofReduceBool`, `native_decide`, and any `axiom`/`opaque` **declaration** — including `private`/`protected`/`noncomputable`/`scoped`/`local`/`partial`-prefixed and **indented** ones — searched after comment and string removal. |
| **raw hits in comments** | the three tokens counted in the raw text, i.e. inside docstrings/`--` comments. A separate column because these are exactly the hits a naive `grep` gate reports (§5-F4). |
| **in v2.1 (246)** | membership in v2.1's `check2_axiom_sweep.per_module_swept` — the only set that has ever actually been axiom-swept. |
| **NOT YET GATED** | `YES` ⇔ **not** in the v2.1 246. A fresh `.olean` does **not** make a module gated: it means `lean` compiled it once, not that its declarations were swept. |
| **in frozen v2.2 set (291, FAILED)** | membership in `audit-v22`'s frozen `build_order`. **Confers no status at all** — see §5-F3. |

### 2.3 What this ledger does *not* claim

* It is a **syntactic** scan. "No forbidden tokens in code" is **not** "axiom-free"; only executing
  `#print axioms` (or a kernel check) establishes an axiom set, and per task rules nothing was built here.
* A fresh `.olean` is **build hygiene**, not verification: it still trusts `native_decide` /
  `Lean.ofReduceBool` for any `decide`-by-compilation leaf inside it.
* None of these modules contributes to the 246 / 155,125 / 6,202 / 1,528 aggregate.

---

## 3. Which requested names exist

| Requested | Present | Absent |
| :--- | :-- | :-- |
| `A276`–`A281` (+`A282` *if it exists*) | A276, A277, A278, A279, A280, A281, **A282** | — |
| `S68`–`S73` | S68, S69, S70, S71, S72 | `S73` |
| `BP119`–`BP132` | BP119 … BP131 (13 modules) | `BP132` |
| `Round117`–`Round124` | Round117 … Round122 (6) | `Round123`, `Round124` |
| `Structural77`–`Structural85` | Structural77 … Structural84 (8) | `Structural85` |
| `CaseI74`–`CaseI79` | CaseI74, CaseI76, CaseI77, CaseI78 | `CaseI75`, `CaseI79` |

⇒ **43 modules** in scope. `A282WidthOneHundredSixtyFourAndOneHundredSixtySix.lean` did **not** exist at
the first scan of this task (`16:09`) and appeared at `16:14:12` — during the measurement window. It is
included because the brief said "A282 if it exists"; a count of 42 reflects the tree ~5 minutes earlier.

---

## 4. The ledger

#### Front A — width tower — `scratch-codex/persist-a-width/` — 7 modules

| Module | Bytes | Lines | `#print axioms` | `.olean` | `.olean` ≥ `.lean` | forbidden tokens in **code** | raw hits *in comments* (`sorryAx`/`Lean.ofReduceBool`/`native_decide`) | in v2.1 (246) | **NOT YET GATED** | in frozen v2.2 set (291, FAILED) | sha256[:16] |
|:---|---:|---:|---:|:--:|:--:|:--|:--:|:--:|:--:|:--:|:--|
| `A276WidthOneHundredFortyTwoAndOneHundredFortyEight` | 44,997 | 862 | 69 | yes | yes | none | 1/2/2 | **no** | **YES** | yes | `1c4bfcda2a8a49c9` |
| `A277WidthOneHundredFortySixAndOneHundredFiftyTwo` | 45,216 | 864 | 69 | yes | yes | none | 1/2/2 | **no** | **YES** | yes | `1f0e62d7fa5d8e76` |
| `A278WidthOneHundredFiftyAndOneHundredFiftySix` | 44,828 | 862 | 69 | yes | yes | none | 1/2/2 | **no** | **YES** | yes | `3ebbfabf395208a5` |
| `A279WidthOneHundredFiftyFourAndOneHundredSixty` | 44,468 | 865 | 69 | yes | yes | none | 1/2/2 | **no** | **YES** | yes | `9cb3bdad922df46f` |
| `A280WidthOneHundredFiftyEightAndOneHundredFortyFour` | 45,015 | 866 | 69 | yes | yes | none | 1/2/2 | **no** | **YES** | yes | `27fcd81bc97a3933` |
| `A281WidthOneHundredSixtyAndOneHundredSixtyTwo` | 45,502 | 886 | 70 | yes | yes | none | 1/2/2 | **no** | **YES** | no | `066dad8423e43ad8` |
| `A282WidthOneHundredSixtyFourAndOneHundredSixtySix` | 46,089 | 886 | 70 | **no** | **no** | none | 1/2/2 | **no** | **YES** | no | `89cd757a3a3dc162` |

*Subtotal: **7** modules · **316,115** bytes · **6,091** lines · **485** `#print axioms` · `.olean` present **6/7** · fresh **6/7** · v2.1-gated **0** · not yet gated **7***

#### Front B — layer tables — `scratch-codex/persist-b/` — 5 modules

| Module | Bytes | Lines | `#print axioms` | `.olean` | `.olean` ≥ `.lean` | forbidden tokens in **code** | raw hits *in comments* (`sorryAx`/`Lean.ofReduceBool`/`native_decide`) | in v2.1 (246) | **NOT YET GATED** | in frozen v2.2 set (291, FAILED) | sha256[:16] |
|:---|---:|---:|---:|:--:|:--:|:--|:--:|:--:|:--:|:--:|:--|
| `S68LayerTableGapThreeBounds` | 18,605 | 372 | 14 | yes | yes | none | 0/1/2 | yes | no | yes | `b37b34a06624638c` |
| `S69LayerTableUniversalBalanceMaster` | 30,461 | 602 | 25 | yes | yes | none | 0/1/1 | yes | no | yes | `e6a4230853531a52` |
| `S70LayerTableGapThreeTwoTailMaster` | 37,248 | 718 | 12 | yes | yes | none | 0/1/1 | yes | no | yes | `fe8afdd9bbec9f24` |
| `S71LayerTableSingleBranchMaster` | 23,748 | 468 | 13 | yes | yes | none | 0/1/1 | **no** | **YES** | yes | `6243d746943b72e8` |
| `S72LayerTableSpanEightGate` | 37,186 | 735 | 19 | yes | yes | none | 0/1/1 | **no** | **YES** | no | `c9f295430d1e0cf5` |

*Subtotal: **5** modules · **147,248** bytes · **2,895** lines · **83** `#print axioms` · `.olean` present **5/5** · fresh **5/5** · v2.1-gated **3** · not yet gated **2***

#### Front B′ — gap-three kills — `scratch-codex/persist-bprime/` — 13 modules

| Module | Bytes | Lines | `#print axioms` | `.olean` | `.olean` ≥ `.lean` | forbidden tokens in **code** | raw hits *in comments* (`sorryAx`/`Lean.ofReduceBool`/`native_decide`) | in v2.1 (246) | **NOT YET GATED** | in frozen v2.2 set (291, FAILED) | sha256[:16] |
|:---|---:|---:|---:|:--:|:--:|:--|:--:|:--:|:--:|:--:|:--|
| `BP119GapThreeBranch3ABlackSuccCompleteKill` | 56,325 | 1,232 | 4 | yes | yes | none | 0/1/2 | yes | no | yes | `9728b693c942ce25` |
| `BP120GapThreeBranch3AWhiteC0CompleteKill` | 56,921 | 1,101 | 3 | yes | yes | none | 0/1/2 | yes | no | yes | `a7954d8fdbf5b3de` |
| `BP121GapThreeMasterReduction` | 18,291 | 381 | 9 | yes | yes | none | 0/1/1 | yes | no | yes | `23ea9ed7fed47373` |
| `BP122GapThreeBranch3B6BlackSuccKill` | 41,004 | 978 | 6 | yes | yes | none | 0/1/1 | yes | no | yes | `f531dccce4f26c99` |
| `BP123GapThreeBranch3B6CompleteKill` | 20,206 | 424 | 7 | yes | yes | none | 0/1/1 | yes | no | yes | `2ae62c842af1a5f3` |
| `BP124GapThreeUniversalWhiteC0Reduction` | 19,693 | 398 | 7 | yes | yes | none | 0/1/1 | yes | no | yes | `ad513e11e0e3bd90` |
| `BP125GapThreeBranch3ACaseAAndB2Kill` | 55,796 | 1,140 | 7 | yes | yes | none | 0/1/1 | yes | no | yes | `7b1bdeede304a2ef` |
| `BP126GapThreeBranch3B6TailKill` | 42,513 | 850 | 9 | yes | yes | none | 0/1/1 | **no** | **YES** | yes | `b22fabd229334dc5` |
| `BP127GapThreeSingleBranchMaster` | 27,777 | 562 | 15 | yes | yes | none | 0/1/1 | **no** | **YES** | yes | `a8b5a9259497ce34` |
| `BP128GapThreeBranch3B6BottomSheetKill` | 32,729 | 685 | 9 | yes | yes | none | 0/0/0 | **no** | **YES** | no | `8d93d25ba18284a9` |
| `BP129GapThreeSingleBlackVReduction` | 29,304 | 602 | 11 | yes | yes | none | 0/1/1 | **no** | **YES** | yes | `dc48f8c5f9de7002` |
| `BP130GapThreeBranch3B6BlackVFinalKill` | 34,393 | 801 | 6 | **no** | **no** | none | 0/1/1 | **no** | **YES** | no | `613dc827da6cc48a` |
| `BP131PortVoltageLowerBounds` | 49,872 | 1,005 | 49 | **no** | **no** | none | 0/1/1 | **no** | **YES** | no | `f4da0c660a4fbbed` |

*Subtotal: **13** modules · **484,824** bytes · **10,159** lines · **142** `#print axioms` · `.olean` present **11/13** · fresh **11/13** · v2.1-gated **7** · not yet gated **6***

#### Front C — rank / deficit ladder — `scratch-codex/persist-c/` — 6 modules

| Module | Bytes | Lines | `#print axioms` | `.olean` | `.olean` ≥ `.lean` | forbidden tokens in **code** | raw hits *in comments* (`sorryAx`/`Lean.ofReduceBool`/`native_decide`) | in v2.1 (246) | **NOT YET GATED** | in frozen v2.2 set (291, FAILED) | sha256[:16] |
|:---|---:|---:|---:|:--:|:--:|:--|:--:|:--:|:--:|:--:|:--|
| `Round117MultiEdgeDeficitObstruction` | 20,269 | 432 | 17 | yes | yes | none | 0/0/1 | yes | no | yes | `f647d3f9fa853770` |
| `Round118RankThreeMultiEdgeSharp` | 48,422 | 1,028 | 63 | yes | yes | none | 0/0/1 | yes | no | yes | `21174e0a26183480` |
| `Round119RankTwentyAndFrontCMasterV7` | 41,425 | 811 | 42 | yes | yes | none | 1/0/1 | yes | no | yes | `d76c298896724811` |
| `Round120RankTwentyOneAndDeficitLadder` | 43,277 | 875 | 64 | yes | yes | none | 0/1/1 | **no** | **YES** | yes | `008d7f8b56cee55e` |
| `Round121RankTwentyTwoAndThreeEdgeDeficit` | 52,392 | 1,044 | 65 | yes | yes | none | 0/1/1 | **no** | **YES** | yes | `c15384f705f186b7` |
| `Round122RankTwentyThreeAndFourEdgeDeficit` | 47,984 | 956 | 59 | yes | yes | none | 0/1/1 | **no** | **YES** | no | `ab563ab1cba10c0f` |

*Subtotal: **6** modules · **253,769** bytes · **5,146** lines · **310** `#print axioms` · `.olean` present **6/6** · fresh **6/6** · v2.1-gated **3** · not yet gated **3***

#### Front D — lower-half full-linear — `scratch-codex/persist-d/` — 8 modules

| Module | Bytes | Lines | `#print axioms` | `.olean` | `.olean` ≥ `.lean` | forbidden tokens in **code** | raw hits *in comments* (`sorryAx`/`Lean.ofReduceBool`/`native_decide`) | in v2.1 (246) | **NOT YET GATED** | in frozen v2.2 set (291, FAILED) | sha256[:16] |
|:---|---:|---:|---:|:--:|:--:|:--|:--:|:--:|:--:|:--:|:--|
| `Structural77LowerHalfR2FullLinear` | 69,794 | 1,661 | 56 | yes | yes | none | 0/0/1 | yes | no | yes | `6db7ecab4833f63f` |
| `Structural78LowerHalfR3FullLinear` | 256,266 | 4,605 | 24 | yes | yes | none | 0/0/1 | yes | no | yes | `05c92068e052f66f` |
| `Structural79AllObliqueMasterV5` | 18,022 | 359 | 5 | yes | yes | none | 0/1/1 | yes | no | yes | `8e57d13ad1961f80` |
| `Structural80LowerHalfR4FullLinear` | 112,417 | 2,564 | 40 | yes | yes | none | 0/0/1 | **no** | **YES** | yes | `a78b33d445a34756` |
| `Structural81LowerHalfR3OddFullLinear` | 70,033 | 1,611 | 55 | yes | yes | none | 0/1/1 | **no** | **YES** | yes | `010e68995d3dad53` |
| `Structural82LowerHalfR5FullLinear` | 120,493 | 2,620 | 86 | yes | yes | none | 0/1/1 | **no** | **YES** | no | `95c78eefb1d8c46d` |
| `Structural83LowerHalfR6FullLinear` | 13,057 | 292 | 21 | yes | yes | none | 0/1/1 | **no** | **YES** | no | `f10066e970c6f184` |
| `Structural84LowerHalfR6EvenFullLinear` | 158,878 | 3,216 | 44 | yes | yes | none | 0/1/1 | **no** | **YES** | no | `dfb9af7c6a9b52d6` |

*Subtotal: **8** modules · **818,960** bytes · **16,928** lines · **331** `#print axioms` · `.olean` present **8/8** · fresh **8/8** · v2.1-gated **3** · not yet gated **5***

#### Front D — Case I families — `scratch-codex/persist-d/` — 4 modules

| Module | Bytes | Lines | `#print axioms` | `.olean` | `.olean` ≥ `.lean` | forbidden tokens in **code** | raw hits *in comments* (`sorryAx`/`Lean.ofReduceBool`/`native_decide`) | in v2.1 (246) | **NOT YET GATED** | in frozen v2.2 set (291, FAILED) | sha256[:16] |
|:---|---:|---:|---:|:--:|:--:|:--|:--:|:--:|:--:|:--:|:--|
| `CaseI74TwelveFamilyMaster` | 37,296 | 854 | 87 | yes | yes | none | 0/1/1 | yes | no | yes | `cfeee4d8d142bc24` |
| `CaseI76FifthFamilyLinearExcess` | 397,062 | 5,052 | 30 | **no** | **no** | none | 0/0/1 | **no** | **YES** | no | `ff9b494e0c574412` |
| `CaseI77SixthFamilyLinearExcess` | 340,862 | 4,064 | 120 | **no** | **no** | none | 0/0/1 | **no** | **YES** | no | `2c1c4b7dfc33c956` |
| `CaseI78ThirteenthFamilyExcess` | 139,285 | 1,699 | 46 | **no** | **no** | none | 0/1/1 | **no** | **YES** | no | `745a4d0ff6008e35` |

*Subtotal: **4** modules · **914,505** bytes · **11,669** lines · **283** `#print axioms` · `.olean` present **1/4** · fresh **1/4** · v2.1-gated **1** · not yet gated **3***

### Totals

| front | modules | bytes | lines | `#print axioms` | `.olean` present | `.olean` ≥ `.lean` | in v2.1 (246) | **NOT YET GATED** | in frozen v2.2 set (291, FAILED run) |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **A** — width tower | 7 | 316,115 | 6,091 | 485 | 6/7 | 6/7 | 0 | **7** | 5 |
| **B** — layer tables | 5 | 147,248 | 2,895 | 83 | 5/5 | 5/5 | 3 | **2** | 4 |
| **B′** — gap-three kills | 13 | 484,824 | 10,159 | 142 | 11/13 | 11/13 | 7 | **6** | 10 |
| **C** — rank / deficit ladder | 6 | 253,769 | 5,146 | 310 | 6/6 | 6/6 | 3 | **3** | 5 |
| **D** — lower-half full-linear | 8 | 818,960 | 16,928 | 331 | 8/8 | 8/8 | 3 | **5** | 5 |
| **D** — Case I families | 4 | 914,505 | 11,669 | 283 | 1/4 | 1/4 | 1 | **3** | 1 |
| **TOTAL** | **43** | **2,935,421** | **52,888** | **1634** | **37/43** | **37/43** | **17** | **26** | 30 |

---

## 5. Findings

**F1 — 26 of 43 post-v2.1 modules are NOT YET GATED.** Only **17** sit inside the v2.1 246
axiom sweep:

- `S68LayerTableGapThreeBounds`, `S69LayerTableUniversalBalanceMaster`, `S70LayerTableGapThreeTwoTailMaster`
- `BP119GapThreeBranch3ABlackSuccCompleteKill`, `BP120GapThreeBranch3AWhiteC0CompleteKill`,
  `BP121GapThreeMasterReduction`, `BP122GapThreeBranch3B6BlackSuccKill`,
  `BP123GapThreeBranch3B6CompleteKill`, `BP124GapThreeUniversalWhiteC0Reduction`,
  `BP125GapThreeBranch3ACaseAAndB2Kill`
- `Round117MultiEdgeDeficitObstruction`, `Round118RankThreeMultiEdgeSharp`,
  `Round119RankTwentyAndFrontCMasterV7`
- `Structural77LowerHalfR2FullLinear`, `Structural78LowerHalfR3FullLinear`, `Structural79AllObliqueMasterV5`
- `CaseI74TwelveFamilyMaster`

Everything else has never had its declarations swept in any audit that actually
completed.

**F2 — 6 modules have no `.olean` at all**, so in this checkout they have **never been compiled** and
no kernel check of any kind exists for them: `A282WidthOneHundredSixtyFourAndOneHundredSixtySix`, `BP130GapThreeBranch3B6BlackVFinalKill`, `BP131PortVoltageLowerBounds`, `CaseI76FifthFamilyLinearExcess`, `CaseI77SixthFamilyLinearExcess`, `CaseI78ThirteenthFamilyExcess`. Their sizes (up to 397 KB / 5,052 lines) make them the
largest wholly unverified items in the set. Both `.olean` columns read `no` for them, and their
`#print axioms` directives cannot possibly have been executed — there is no artifact to run them from.

**F3 — the frozen v2.2 set (291 modules) is not a gate.** `scratch-codex/audit-v22/audit_v22_report.json`
records `verdict: "FAIL"`, `verdict_reason: "frozen module set is inconsistent"`,
`summary.modules_audited = 0`, and nine `failures` of the form *"BUILD_ORDER is not topological: … needs
… first"* (e.g. *S71LayerTableSingleBranchMaster needs BP127GapThreeSingleBranchMaster first*); its
`run.log` also records `7,786 public declarations; v2.1 regression FAIL` against the 6,202 baseline. So
**30 of 43** modules appear in that frozen list and **that confers nothing**: 13 are in
v2.2 *only* (`A276WidthOneHundredFortyTwoAndOneHundredFortyEight`, `A277WidthOneHundredFortySixAndOneHundredFiftyTwo`, `A278WidthOneHundredFiftyAndOneHundredFiftySix`, `A279WidthOneHundredFiftyFourAndOneHundredSixty`, `A280WidthOneHundredFiftyEightAndOneHundredFortyFour`, `S71LayerTableSingleBranchMaster`, `BP126GapThreeBranch3B6TailKill`, `BP127GapThreeSingleBranchMaster`, `BP129GapThreeSingleBlackVReduction`, `Round120RankTwentyOneAndDeficitLadder`, `Round121RankTwentyTwoAndThreeEdgeDeficit`, `Structural80LowerHalfR4FullLinear`, `Structural81LowerHalfR3OddFullLinear`) and 13 are in **neither** set (`A281WidthOneHundredSixtyAndOneHundredSixtyTwo`, `A282WidthOneHundredSixtyFourAndOneHundredSixtySix`, `S72LayerTableSpanEightGate`, `BP128GapThreeBranch3B6BottomSheetKill`, `BP130GapThreeBranch3B6BlackVFinalKill`, `BP131PortVoltageLowerBounds`, `Round122RankTwentyThreeAndFourEdgeDeficit`, `Structural82LowerHalfR5FullLinear`, `Structural83LowerHalfR6FullLinear`, `Structural84LowerHalfR6EvenFullLinear`, `CaseI76FifthFamilyLinearExcess`, `CaseI77SixthFamilyLinearExcess`, `CaseI78ThirteenthFamilyExcess`). A future v2.3 has to fix the
topological order **and** re-derive the declaration baseline before any of this becomes gating.

**F4 — forbidden tokens: 0 in code; 42 of 43 hit in comments.** After stripping, **not one** of
the 43 modules contains `sorryAx`, `Lean.ofReduceBool`, `native_decide`, or an `axiom`/`opaque`
declaration. But the raw text of 42 of 43 *does* mention them, always in docstrings that
pre-emptively deny them (e.g. `0 axiom, 0 native_decide … no sorryAx, no Lean.ofReduceBool`). The only
module with zero raw hits is `BP128GapThreeBranch3B6BottomSheetKill`. **Consequence**: `scripts/gate_one.sh` greps the raw source
(`grep -n 'sorryAx|Lean.ofReduceBool|^axiom |^opaque |native_decide|implemented_by' "$FILE"`), so its
"forbidden tokens in SOURCE" block is non-empty — and misleading — for 42 of 43 modules. That
column means "mentions the token", not "uses the token". The code-level column above is the corrected
reading and needs no repo change to be useful.

**F5 — the A-front asserts the most about itself and is gated the least.** A276–A280 carry 69 `#print axioms` directives each, and
A281 / A282 carry 70 and closes with a block claiming `0 axiom`, `0 native_decide`,
`0 Classical.choice`. **None of A276–A282 is in v2.1**, and A281/A282 are in neither audit set. The front
with the strongest self-description has the weakest gate coverage — that asymmetry is the single most
important line in this ledger.

**F6 — the v2.1 anchor has already drifted on disk** (§6): `Σ lines` over the 246 audited modules is
155,165 today, not 155,125, and the whole delta is one module.

**F7 — the tree was live during this measurement, so the table is a snapshot.** Between `15:54` and `16:14`
other waves modified `CaseI78` (15:56), `Structural82` (15:58), `S72` (16:04), `Structural84` (16:07),
`CaseI77` (16:09), `CaseI76` (16:10), and created `A282` (16:14), while `scripts/gate_one.sh` was running on
`S72`, `BP130`, `Structural84`, `CaseI78`, `CaseI76`, `Structural82`. `.olean` presence is therefore the most
volatile column (37 of 43 present at the stamp, with several of the missing ones queued in a running
gate). **Re-run §2.1 before citing any `.olean` cell.**

**F8 — 1634 `#print axioms` directives across 43 modules, none of them executed here.** Counts range from
3 (`BP120GapThreeBranch3AWhiteC0CompleteKill`, 1101 lines) to 120 (`CaseI77SixthFamilyLinearExcess`, 4064 lines). A directive
count is a declaration of intent, not coverage: 3 directives on a 1,101-line module does not cover its
surface, and 120 on a 4,064-line module may still miss declarations. No axiom-freeness inference should be
drawn from these counts.

---

## 6. Anchor drift: `BP102GapThreeUnconditional` (+40 lines) is *inside* the v2.1 246

```
modules whose recorded lines != disk lines: 1
   BP102GapThreeUnconditional   disk 164   report 124   delta +40
```

`scratch-codex/persist-bprime/BP102GapThreeUnconditional.lean` has **164** lines on disk and **124** in
`audit_v21_report.json` (`checks.check4_counts.per_module`). The timeline closes exactly:

| Event | Local `+0800` | UTC |
| :--- | :--- | :--- |
| Audit v2.1 `generated` | `2026-12-09T14:29:23` | `06:29:23` |
| `BP102….lean` mtime (164-line version) | `14:39:53` | `06:39:53` |
| `BP102….olean` mtime (rebuilt) | `14:45` | `06:45` |
| v2.2 spots it | `run.log` at `16:06`: *"BP102GapThreeUnconditional: missing olean"*, rebuilds it | `08:06` |

The audit therefore read the 124-line version, and the file grew by 40 lines **ten minutes after** the audit
closed. Note the trap: **audit timestamps are local `+0800`, whereas the Daytona log timestamps are UTC** —
comparing them naively makes the file look older than the audit. Consequences:

* **155,125 is a frozen-snapshot figure.** Today's tree over the same 246 modules totals **155,165**
  (+40, entirely `BP102`). Cite 155,125 only as "at audit time".
* The other 245 audited modules still match their recorded line counts exactly, so the drift is isolated and
  the rest of the snapshot remains an accurate description of disk.
* `BP102` keeps a **fresh** `.olean` (rebuilt 14:45, again by v2.2 at 16:06): build hygiene is intact while the
  audited text no longer is. This is precisely the case where `.olean` freshness is silent about provenance,
  which is why §2.2 refuses to call a fresh `.olean` "gated".

---

## 7. Bottom line

* **43** modules post-date Audit v2.1 in these six requested ranges: **2,935,421** bytes,
  **52,888** lines, **1634** `#print axioms` directives.
* **17** are in the v2.1 audit set; **26** are **NOT YET GATED / NOT YET IN AN AUDIT SET**.
* **6** have no `.olean` at all → never compiled → no kernel check of any kind.
* **0** of 43 contain `sorryAx`, `Lean.ofReduceBool`, `native_decide`, `axiom` or `opaque` in **code**;
  the same tokens appear in the *comments* of 42 of 43, which is what the repo's `grep` gate reports.
* The v2.1 anchor is 246 / 155,125 / 6,202 / 1,528 **at audit time**; today's disk total is **155,165** (§6).
  The v2.2 attempt (291 modules) **FAILED** and gated nothing (§5-F3).
