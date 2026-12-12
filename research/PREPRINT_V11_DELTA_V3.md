# Preprint v11 — Appendix R, delta 3: round 30 absorbed

**Lane:** F10, round 31 (paper / delta). **Owned file:** this one only.
**Snapshot:** `2026-12-10 09:5x +08:00`, checkout `release/v0.1-2026-12-08`.
**Predecessor:** `research/PREPRINT_V11_DELTA_V2.md` (`cc3f6655`, 817 lines, 66,384 B), which
absorbed round 29. This file absorbs round 30 in the same skeleton (§0–§9) and does **not**
re-open delta 2's findings except where round 30 changed their status (§6).

**What this document is.** Eight round-30 rows — **seven gated `.lean` modules and one paper** —
each carrying a pair: what the result **licenses** and what it **does not license**. Round 30 is
the first round in this campaign in which a gated module *refutes* two sentences the Lead had
written (A296's `43` at `L = 6`, and the `43·2^(L-6)` recurrence behind it), so the
`DOES-NOT-LICENSE` column is load-bearing rather than decorative.

**What it is not.** Not a release, not a claim that any front is closed, not a claim that any
`def : Prop` is proved, not a claim that a census row is a kernel `∃`, and not a re-grade of the
round-29 modules beyond what the round-30 tool and archive printed. No `.lean` file was compiled,
built, edited or run for this document; no `lake build`; no `SingleBlackEarly`/`SingleBlackFull`;
no Codex, no Antigravity, no network.

**What I executed, and what I did not.** `md5sum`, `stat`, `wc -l`, `grep`, `find`, `ls`, and
`python3` **not once** — every number below is read from a `.lean` byte, a `.summary`, a
`.lean.log`, a `.gate`/`LEAD_RUN` text, or recomputed by `grep -c` over those artifacts. I ran
**no** Lean, **no** gate tool, **no** census script. Where an artifact is missing, §7 says so.

---

## 0. Reading guide

### 0.1 Scope tags (inherited from delta 1 §0.1 and delta 2 §0.1, unchanged)

`[K]` kernel theorem · `[K0]` kernel, axiom-free · `[KD]` kernel whose content is a finite
`decide` · `[O]` open `def … : Prop` · `[E]` external computation, outside the kernel ·
`[?]` self-reported verdict with no tool mark · `[N]` **no artifact**.

**`def : Prop` is never counted as a theorem**, and the count pattern stays the arity-aware one
adopted in delta 2 §0.1 / §3b:

```
^\s*(noncomputable )?def +\w+.*: *Prop
```

All seven round-30 modules print `def:Prop=0` under that pattern (table below), so this round has
no `defs_prop=0/1` row and therefore no repetition of the round-29 `s102_decides` defect.

### 0.2 Citation key — the seven round-30 modules

| key | path | md5 (8) | lines | bytes | thm | prints | `def:Prop` | rows `[]` | rows w/ `choice` |
| :--- | :--- | :--- | ---: | ---: | ---: | :-: | :-: | :-: | :-: |
| `[CI94]` | `scratch-codex/persist-d/CaseI94ThirdFamilyWitness.lean` | `a8d864d9` | 170 | 6,816 | 9 | 9 | 0 | **7** | **2** (inherited) |
| `[S105]` | `scratch-codex/persist-b/S105BotPhaseWordIndependence.lean` | `d0baa9e4` | 212 | 10,079 | 11 | 11 | 0 | 8 | 0 |
| `[A297]` | `scratch-codex/persist-a-width/A297CutFreeDensityThreePoints.lean` | `36008f94` | 155 | 6,518 | 11 | 11 | 0 | 2 | 0 |
| `[BP144]` | `scratch-codex/persist-bprime/BP144TurnAnglePopcountIdentity.lean` | `8869aef7` | 296 | 14,195 | 15 | 15 | 0 | 3 | 0 |
| `[S103]` | `scratch-codex/persist-b/S103SurvivorPopcountParity.lean` | `a066a87d` | 236 | 10,612 | 14 | 14 | 0 | **6** | 0 |
| `[S104]` | `scratch-codex/persist-b/S104TraceDriftConcatSplit.lean` | `2831c47e` | 508 | 22,998 | 39 | 39 | 0 | 20 | 0 |
| `[R140]` | `scratch-codex/persist-c/Round140RankUsedFiniteWindowGate.lean` | `746740c5` | 306 | 13,180 | 12 | 12 | 0 | 7 | 0 |
| **Σ** | — | — | 1,883 | 84,398 | **111** | **111** | **0** | **53** | **2** |

Counts are mine: `grep -cE '^(private |protected )?(theorem|lemma) '` against
`grep -cE '^#print axioms'`, then the arity-aware `def:Prop` pattern; the `[]` and `choice`
columns are `grep -c 'does not depend on any axioms'` and `grep -c 'Classical.choice'` over each
archived `.lean.log`. Private declarations: **0** in all seven. Every one is `md5 stable: yes`
inside its own `.summary`. The two `choice` rows are `[CI94]`:103 and `[CI94]`:146, inherited from
`case91_W_b2_A` and disclosed in the file; **no round-30 module declares an axiom, and none
carries `Classical.choice` of its own.**

**One module that delta 2 had to exclude, and round 30 gated:** `CaseI94ThirdFamilyWitness`
(`a8d864d9`, 170 lines) stood on disk with no `.summary`, no `.lean.log` and no archive entry at
round 29 (delta 2 §0.2, §7 U4). It now has all three plus `VERDICT: PASS` (§2.1) — so delta 2's
"3 of 72 is not a sentence this delta licenses" is lifted **by bytes**, and this file writes
**3 of 72**.

### 0.3 The round-30 gate archive — nine summaries, eight author fingerprints, zero `GATE_VERDICT=`

`research/gate-logs-2026-12-10-round30/` held **19** files when I first listed it and **21** when
I last did (`SUMMARY.md` and `A297_independent_python_check.py` were appended while §8 was being
written), so every count in this document is `(md5, lines)`-qualified rather than bare. At the
final listing: **9** `.summary` files, **7** `.lean.log` files, `F9_CENSUS_ROUND30.summary` +
`…_LEAD_RUN.txt`, `GATE_TOOL_ROUND30_LEAD_GATE.md` + `…_LEAD_RUN.txt`, and the archive's own
`SUMMARY.md` index.

`grep -c 'GATE_TOOL=' *.summary` returns **8 of 9**: `A297`, `BP144`, `CaseI94`,
`F9_CENSUS_ROUND30`, `Round140`, `S103`, `S104`, `S105` all carry `GATE_TOOL=manual-by-lead`.
The ninth, `S103SurvivorPopcountParity.lane.summary`, carries none — **because it is the lane's
self-report, not a gate record**, and the Lead's separate `S103SurvivorPopcountParity.summary`
does carry the marker. Round 29's §6 L5 (two summaries without a fingerprint) is therefore
**discharged for round 30**: 8/8 Lead gates fingerprinted, 0 `[?]`-shaped gate records.

`grep -h 'GATE_VERDICT=' *.summary` returns **nothing** — exit status 1, on all nine files.
Round 30 expresses each verdict as free text: **eight** of the nine summaries carry a `VERDICT:`
line — `VERDICT: PASS` seven times (two with trailing prose, `A297` and `R140`) and
`VERDICT: PASS_PARTIAL` once (`S105`) — and the ninth (`S103…lane.summary`) carries none, because
it is a lane self-report. That is a **new archival defect**, and it is §3a: the
round-28/29 counting method ("how many summaries say exactly `PASS`") **cannot be re-run on the
round-30 bytes at all**.

`GATE_TOOL_ROUND30_LEAD_RUN.txt` (149 lines, `7235f652…`) is the tool's own batch over **19**
paths: the 13 round-29 modules plus **6 `MISSING`** rows. Those six are not absences — five name
files that exist under different names (`S103BotLayerFluxWitness` vs the real
`S103SurvivorPopcountParity`, and so on for `S104`, `S105`, `BP144`, `A297`), and the sixth names
a module that was never dispatched. `GATE_TOOL_ROUND30_LEAD_GATE.md` records the defect and
refuses to edit the frozen tool; §3b, §6 L6, §7 U13.

**Two obligations from round 29 that round 30 actually met:**

* the four-name aggregate is fixed. `GATE_TOOL_ROUND30_LEAD_RUN.txt` prints
  `AGGREGATE_PARTITION: all_pass=7 partial=4 rejected=2 failed=0 missing=6` and
  `GATE_VERDICT=REJECTED_PRESENT (aggregate; modules=19, …)` — `FAIL` no longer denotes a batch
  of partials (delta 2 §6 L11);
* the class-P reason line no longer claims `#print axioms` cannot see a private declaration; it
  now says a private declaration is addressable **only inside its own module**, which is the
  measured fact (delta 2 §3a; tested again in `GATE_TOOL_ROUND30_LEAD_GATE.md` on Lean 4.36.0).

### 0.4 Tools, reports and papers cited

| key | path | md5 (8) | lines | bytes | mtime |
| :--- | :--- | :--- | ---: | ---: | :--- |
| `[GATE30]` | `scripts/gate_round30.py` | `1bef5151` | 2,477 | 108,082 | 2026-12-10 08:55 |
| `[GATE30DOC]` | `research/GATE_TOOL_ROUND30.md` | `f85362fb` | 425 | 24,298 | 2026-12-10 09:03 |
| `[A297PY]` | `research/gate-logs-2026-12-10-round30/A297_independent_python_check.py` | `53454667` | 48 | 1,436 | 2026-12-10 09:4x |
| `[F9C30]` | `scripts/fam17_witness_census_round30.py` | `b4496fa1` | 1,836 | 94,500 | 2026-12-10 09:03 |
| `[F9-30]` | `research/F9_ROUND30.md` | `9e49cff1` | 388 | 26,552 | 2026-12-10 09:05 |
| `[DELTA2]` | `research/PREPRINT_V11_DELTA_V2.md` | `cc3f6655` | 817 | 66,384 | 2026-12-10 08:57 |
| `[STATE]` | `research/CAMPAIGN_STATE.md` | `ce2acf33` | 6,071 | 920,826 | 2026-12-10 09:13 |
| `[DAYTONA]` | `research/daytona-2026-12-08/SUMMARY.md` | `1eceb379` | 487 | 35,440 | 2026-12-09 23:01 |

**`[STATE]` is again a moving target.** It read `a30074f4` / 5,896 lines in delta 2's §0.5 and it
reads `ce2acf33` / 6,071 lines here: 175 lines of round-30 heartbeat in ~20 minutes. Every `[STATE]`
citation in this document is therefore a `(md5, line)` pair, never a bare line number — the rule
delta 2 wrote after watching `:221` become `:241`, still binding.

---

## 1. The round-30 delta: eight lanes, eight `LICENSES` / `DOES-NOT-LICENSE` pairs

Rows L1–L7 are the seven gated `.lean` modules; L8 is delta 2, the paper this file succeeds.

| # | lane | keys | ratio | tier | **LICENSES** (what you may write) | **DOES-NOT-LICENSE** (what you may not) |
| :-: | :--- | :--- | :--- | :--- | :--- | :--- |
| L1 | P7 third family-17 class `[CI94]` | `a8d864d9`/170/9 | 9/9 | `[K0]`×7 + `[K]`×2 | "the class `W/b2/A_m-1` has a **kernel inhabitant** at `(t,L,c) = (5,79,false)` (`case94_W_b2_A_inhabited`, `:117`, **`[]`**), with the six hypothesis atoms reproduced verbatim from `CaseI91…:1994` and nothing dropped, added or folded; family 17's kernel-inhabited classes go **2 → 3 of 72**, and **both** classes that are arithmetically forced to `t = 5` (`N/b3/B`@`(5,123,true)`, `W/b2/A_m-1`@`(5,79,false)`) now have kernel witnesses (`[CI93]` + `[CI94]`)." | "family 17 is witnessed"; "a class is closed" — `case91_W_b2_A` was already a theorem, and closing **0** classes is the whole content; "the three assembly obligations (`case91_step_open`, the drift bound, the `q = 7` linear-excess bound)"; "`cap86` is proved"; "69/72 are proved" — they are `[E]` (§2.1, §4.5). |
| L2 | P3 bot-phase word independence `[S105]` | `d0baa9e4`/212/11 | 11/11 | `[K]`+`[K0]`×8 | "the bot-phase count is a **multiset statistic of the arc record, not an order statistic**: `List.Perm (arcMult P w1) (arcMult P w2) → botPhaseCount P w1 = botPhaseCount P w2` (`s105_botPhaseCount_perm`, `:154`, `[propext, Quot.sound]`), with the two ingredients `s105_botLayerOf_perm` (`:131`) and `s105_botCount_perm` (`:142`) proved as real `List` inductions, and the `rfl` bridges `:109`/`:113` linking the file's own vocabulary to `S102`'s." | "the headline `s105_botPhaseCount_congr_arcMult` (`:122`) is content" — it is `unfold; rw [h]` and cannot fail (§2.2); "**`BotOccupied` is not a function of `w`**" — **not quotable**, `BotOccupied` takes `m` as an argument (`S105`'s own gate summary, §2.2); "the `∃` pair with same `arcMult` and different phase count was sought and found impossible" — that `∃` is unsatisfiable **by definition**, i.e. the brief was ill-posed, not a hope retired. |
| L3 | P5 cut-free three points `[A297]` | `36008f94`/155/11 | 11/11 | `[K]` | "at `n = 5` the cut-free counts are kernel-equal to **48** (`L=6`, `:51`), **172** (`L=8`, `:66`), **688** (`L=10`, `:74`), jointly at `:81` and as `[6,8,10].map … = [48,172,688]` at `:92`; the kernel **refutes** the commissioned `43` (`a297_L6_not_43`, `:57`); and the sharp `Nat` threshold is `688 ≤ C^10 → 2 ≤ C` (`:102`), with both sides closed (`:113`, `:117`)." | "the density is `43/64` at every even `L ≥ 6`" — **false at `L = 6`**, where it is `48/64 = 3/4`; "`43·2^(L-6)` is the law" — it is a two-point fit with a fabricated base (§2.3, §6 L1–L2); "a `∀` even-`L` theorem exists" — the file says the opposite in its own docstring (`:79`–`:80`); "`C < 2` is false" — only the `Nat` threshold at `L = 10` is proved; `L = 10` is **reused** from `[A296]`, not recomputed. |
| L4 | P4 turn-angle/popcount identity `[BP144]` | `8869aef7`/296/15 | 15/15 | `[K]` | "BP143's docstring identity is now a theorem: `bp143_Q w N = (N : Int) - 2·popcount w N` (`bp144_Q_eq_popcount`, `:161`), through `popcount = totalLeft` (`:143`) and `totalRight + totalLeft = N`; and `Q`'s stratification is **exactly** popcount's (`bp144_Q_iff_popcount`, `:225`; function form `:251`), i.e. `Q` is the injective linear re-encoding `p ↦ N − 2p` on `ℤ`." | "Front B′ is rescued" — the identity is **negative** structural news: `Q` is an injective linear re-encoding of the popcount, so it carries exactly popcount's information and cannot be a *sharper* port quantity (§2.4, §4.3); "an `o(N)` bound / `tailVoltageSlack` / midpoint / highway consequence"; "15 independent theorems" — `bp144_Q_not_count_free` (`:242`) is the `∀`-closure of `:225` under a new name, so **two of the 15 rows are one statement**; "`popcount = totalLeft` is new here" — the file's own docstring says it restates BP71's `totalLeft_eq_black_count`. |
| L5 | P1 survivor parity `[S103]` | `a066a87d`/236/14 | 14/14 | `[K]`+`[K0]`×6 | "`P % 4 = 0 ∧ candidateGeom P w = true → countTrue w P % 2 = 0` (`s103_candidateGeom_popcount_even`, `:142`), a genuine composition of `[S100]`'s heading normal form (`:144`), its `rfl` conjunct split (`:189`), a period-4 lemma proved by the division algorithm (`:100`, `:112`) and `omega` — hence S101's **measured** 1,444/1,444 becomes a **proved necessary condition**; and parity is **not sufficient**, witnessed in both directions (`:198` vs `:209`, the second being the all-false word at `P = 24`)." | "the `prunePrefix` version is proved" — it is a two-`Bool.and_eq_true` corollary, explicitly **not yet written** (§7 U7); "the `2^24` enumeration is now cheap" — drift and phase stay positional, so a constant factor is removed and the exponential is not (§4.2); "`survivorComplete 24 12` / `no_consistent_word_24` / `¬ ConsistentWord 24 w`"; "every consistent word has even popcount" — the theorem is conditional on `candidateGeom`. |
| L6 | P2 trace/drift split `[S104]` | `2831c47e`/508/39 | 39/39 | `[K]` | "rotation distributes over addition (`s104_rot_add`, `:199`), rotations compose (`s104_rot_comp`, `:210`), and `wordTrace` splits at `m + n` (`s104_trace_split`, `:353`): `position = p1 + R(θ1)·p2`, `heading = R(θ1)·d2` with `θ1 = 90°·(m + 2·countTrue w m)`, with the drift form `s104_drift_split` (`:412`) as the `Prod.fst` corollary." | "this is meet-in-the-middle" — it is the **algebraic precondition** of MITM, not MITM: no compact representation of the half-word feasible set exists (§2.6, §4.2); "it shrinks the `2^24` search"; "`s104_rot_add` is axiom-free" — it is `[propext]`, disclosed at `:195`–`:198` because `Int.neg_add` reaches `omega`; "any `survivorComplete`/`no_consistent_word` consequence". |
| L7 | P6 rank-used window `[R140]` | `746740c5`/306/12 | 12/12 | `[K]` | "over the **four-word dictionary** `[blank, sb, tb, tbd]`, `rUsedUpTo w N ≤ 3` for every `N ≤ 14` (`r140_window_gate`, `:191`), the window is **tight** (`blank` reaches `4` at `N = 15`, `r140_window_sharp`, `:218`), the bound is **attained by a non-blank** word (`sb` at `N = 14`, `:244`), and `r140_window_not_extend` (`:227`) states the locality explicitly; `(W,B) = (14,3)`." | "`∀ s : State, rUsedUpTo s N ≤ 3`" — the file says `This is *not* ∀ s : State` at `:120`–`:121`; "Front C's `rUsedUpTo ≤ 3` obligation is discharged"; "the window extends past 14" — `r140_window_not_extend` is the **negation**; and the `.summary`'s `lines: 309` is a clerical error, the bytes are **306** (§6 L5). |
| L8 | F10 delta 2 `[DELTA2]` | `cc3f6655`/817 | — | paper | "round 29's ten lanes are absorbed with an explicit does-not-license column, eleven prose corrections, a twelve-row UNVERIFIED register and full digests; and it corrected **four** round-29 Lead records, each re-confirmed here from bytes: `GATE_TOOL` **5 of 7** (not 7/7), `fam17_witness_census_round29.py` **1,483** lines (not 1,470), `[A296]` **18** `#print axioms` rows (17 theorems + 1 printed `def:Prop`, so `PRINT_ROWS=17` under-counts), and `0xe75f6f` is the **max-popcount** survivor while the max **value** is `0xffc108`." | "delta 2 is a verification" — it never ran Lean; and its own §6 L1 denominator is wrong: it says "**14** `GATE_VERDICT=` lines" where the round-28 archive holds **13** lines across **14** files (§6 L7); its §4.1 `L = 6 → 43` is **now kernel-refuted** by `[A297]`, so delta 2's Front-A paragraph is superseded, not merely extended. |

**The one thing the delta changes about the campaign's shape:** round 30 produced the **first
kernel refutation of a Lead-written density number** (`43` at `L = 6` → `48`), the **composition**
that turns round 29's measured 1,444/1,444 parity into a general conditional theorem, the **first
kernel `∃` for both** family-17 classes that arithmetic forces to `t = 5` (3/72), the algebraic
**precondition** of meet-in-the-middle, and a **negative** structural result that retires Front B′
harder — while closing **no** front, deciding **no** `def : Prop` obligation, and leaving both the
`2^24` enumeration and the `N = 9` corridor cell exactly where they were. No sentence here says
"first" except where the archive is the first: three of the seven have direct predecessors
(`[CI94]` after `[CI92]`/`[CI93]`, `[BP144]` after `[BP143]`, `[S103]` after `[S101]`) and are
described by what they say, not by where they rank.

---

## 2. Per-lane detail

### 2.1 `[CI94]` — 3 of 72, and the second class that arithmetic forces to `t = 5`

**Established.** Six hypothesis atoms at `(5, 79, false)` — `case94_W_b2_A_ht` (`:74`),
`_hk` (`:77`), `_h1` (`:80`), `_h2` (`:84`), `_h3` (`:88`), `_hleg` (`:92`) — each a `decide` on
closed numerals, each **`[]`**; `case94_W_b2_A_inhabited` (`:117`) is
`∃ (t L : Nat) (c : Bool), t = 5 ∧ L = 79 ∧ c = false ∧ <the whole six-clause bundle>`, **`[]`**;
`_concl` (`:103`) and `_class_witness` (`:146`) import `case91_W_b2_A`'s conclusion and carry
`[propext, Classical.choice, Quot.sound]` **inherited** and disclosed. The Lead diffed the six
atoms against `CaseI91SeventeenthFamilyClasses.lean:1994`'s binder list: nothing dropped, nothing
added, no constant folded in — the one way this lane class can be fake.

**Why this class and not an easy one.** `m86 4 = 0`, so `h2` at `t = 4` reads `17 ≤ −1`, false:
`W/b2/A_m-1` is **arithmetically empty at `t = 4`**, so its inhabitant is the smallest genuine one.
`[CI94]`'s gate summary re-derives this from `a86 5 = 44`, `b86 5 = 39`, `m86 5 = 2`,
`cap86 5 = 124`, `k86 5 79 = 2`, `succPQ … = (118, .north)`, `hleg` margin 6 — a second route to
`[F9C30]`'s `empty-at-t = [4]` flag.

**Ratio and axioms.** 170 lines, 9 theorems, **9/9**, 0 private, 0 `def:Prop`, `EXIT=0` in the
Lead's recompile. **7 rows axiom-free, 2 inherited**; the inherited `choice` enters only through a
theorem the campaign already accepted. Count: **2 → 3 of 72**, and the pair of `t = 5` classes is
now **2 of 2** kernel-inhabited.

**The pairing with `[CI93]` is the result, not either file alone.** Round 29 bought `N/b3/B`; round
30 buys `W/b2/A_m-1`; `[F9C30]`'s `FOURTH_PATH` binds this file's md5 to census row
`W/b2/A_m-1#16 = (5,79,false)` and re-derives `o = 1`, `succ = (118, .north)`, advance `(0,1)`,
`pred90` true, legality true. So the census row and the kernel `∃` are about the same triple — the
check that a witness module and a census can fail independently and did not.

### 2.2 `[S105]` — the multiset statistic, and one sentence that must not be quoted

**Established.** `s105_botLayerOf` (`:99`) is `foldl min` over the arc record's layer column,
`s105_botCount` (`:103`) is its filtered length; `s105_botLayer_eq_botLayerOf` (`:109`) and
`s105_botPhaseCount_eq_botCount` (`:113`) are **`rfl`**; the headline
`s105_botPhaseCount_congr_arcMult` (`:122`) is `unfold; rw [h]` and, as the file says itself
(`:28`–`:30`), "literally the `S102` definition". The real content is the perm trio:
`s105_botLayerOf_perm` (`:131`, `foldl min` invariance with the min-commutativity witness),
`s105_botCount_perm` (`:142`), `s105_botPhaseCount_perm` (`:154`) — three `List` inductions,
`[propext, Quot.sound]`.

**The correct one-sentence reading.** *The bot-phase count is a multiset statistic of the arc
record, not an order statistic.* That is what a downstream lane may use; it is exactly the
statement the three perm theorems prove, and it is strictly weaker than "cheaply decidable", since
the multiset still has to be built.

**The sentence that is not quotable.** The file's docstring says that because
`s102_decides m P w` is defined as `s102_botPhaseCount P w = m`, "`BotOccupied` … is not a function
of `w` alone at fixed `P`". `BotOccupied` takes **`m` as an argument**; the sentence is a
type error dressed as a corollary, and the Lead's gate summary flags it as "the one overreach in
the file". It must not appear in any paper, including this one.

**The brief that was ill-posed, recorded as such.** Round 30's P3 brief asked for an `∃` pair with
the **same** `arcMult`, the **same** popcount and **different** `s102_botPhaseCount`. Given
`S102`:145, `botPhaseCount` is a function of `arcMult`, so no such pair can exist. The lane refused
to fabricate one; the honest reading is "the Lead's Option A was unsatisfiable by construction",
not "a hope was retired by a discovery" (`S105` gate summary).

**Ratio and axioms.** 212 lines, 11 theorems, **11/11**, 0 private, 0 `def:Prop`, `EXIT=0`.
**8 rows axiom-free** (three `rfl`/definitional, five `decide`/corollary rows on the closed-form
word `s105_wA`), 3 rows `[propext, Quot.sound]`. Verdict: **`PASS_PARTIAL`** — coverage clean, content partly
definitional. The tool prints `PASS` on the same bytes and both are right: the tool checks coverage
and cannot see that a theorem is `unfold; rw` (§3e).

### 2.3 `[A297]` — the kernel says `48`, and the campaign's prose says `43`

**Established.** `a297_cutFree_count_L6` (`:51`) is `rw [a296_cutFreeList_length_eq_countP]`
then one `decide` over 64 words = **48**; `a297_L6_not_43` (`:57`) rewrites with it and closes by
`decide`, i.e. the kernel **refutes** `43` at `(n,L) = (5,6)`; `a297_cutFree_count_L8` (`:66`) is
one 256-word `decide` under `maxRecDepth 5000` = **172**; `a297_cutFree_count_L10` (`:74`) is
`exact a296_card_cutFree_5_10` — **reused**, not recomputed, and the docstring says so. The joint
statements `a297_density_law_three_points` (`:81`) and `…_map` (`:92`) are explicit `∧`/`map`
over `[6,8,10]`, with `:79`–`:80` saying "explicitly NOT a claim about every even `L`".

**The threshold, in the right direction.** `a297_C_lower_bound_L10` (`:102`) :
`∀ C : Nat, 688 ≤ C^10 → 2 ≤ C`, by `by_cases 2 ≤ C` and `omega`; `a297_C_threshold_achieved_L10`
(`:113`) is `688 ≤ 2^10` and `a297_C_threshold_not_below_L10` (`:117`) is `¬ (688 ≤ 1^10)`, both
`decide`, both **`[]`**. So the integer threshold is two-sided. The *real* statement
`C ≥ 688^(1/10) = 1.9221` is **not** proved anywhere (§7 U5) — only its `Nat` shadow.

**Where `43` came from, and why the arithmetic looked right.** `172/256 = 43/64` and
`688/1024 = 43/64`; `43` is the **reduced numerator** of the two later densities, not an `L = 6`
count. `[A297PY]` (48 lines, `53454667…`) re-implements the transport from source — `evOd`,
`toBlock`, `Row.ones/sgn/zeros`, `eA/oA`, `A234.pref`, `MatchAt` — and reproduces
**48 / 172 / 688** at `L = 6/8/10`, so the correction is confirmed on two independent stacks
(kernel `decide` and a from-scratch Python rewrite). The A297 gate summary states the
manufacturing path in one line: the recurrence was extrapolated backwards one row from two points
that satisfy it.

**Ratio and axioms.** 155 lines, 11 theorems, **11/11**, 0 private, 0 `def:Prop`, `EXIT=0`.
**2 rows axiom-free** (`:113`, `:117`), 6 `[propext]`, 3 `[propext, Quot.sound]`, **no `choice`**.
Non-vacuity in both directions: `a297_cutFree_witness_L6` (`:123`, the all-false word is cut-free)
and `a297_cutFree_omits_L6` (`:131`, a concrete non-cut-free word).

**Ceiling.** All three points are the **same** naive transport; a richer word→block map is
untouched and unrefuted. Front A is **relocated**, twice over: from "not statable" (round 28) to
"statable at one point" (round 29) to "statable at three points, one of which contradicts the
campaign's prose" (round 30).

### 2.4 `[BP144]` — the identity becomes a theorem and the quantity is demoted

**Established.** `bp144_popcount` (`:99`) is the filter count; `bp144_popcount_succ` (`:104`),
`bp144_leftCount_inc_sum` (`:115`), `bp144_totalLeft_succ` (`:128`) are the three successor lemmas
by `cases` on the bit and the incoming direction; `bp144_popcount_eq_totalLeft` (`:143`) is the
induction; `bp144_Q_eq_popcount` (`:161`) is
`bp143_Q w N = (N : Int) - 2·(bp144_popcount w N : Int)`, derived by rewriting
`bp143_Q_eq_totalRight_sub_totalLeft`, then the popcount bridge, then `totalRight + totalLeft = N`
with an `exact_mod_cast`. BP143's docstring form is now a theorem.

**The negative structural result.** `bp144_Q_iff_popcount` (`:225`) :
`bp143_Q w N = bp143_Q w' N ↔ popcount w N = popcount w' N`, and
`bp144_Q_determined_by_popcount` (`:251`) gives the function form `p ↦ N − 2p`. So on integer
values `Q` and popcount are **linearly interchangeable**: the admissible non-monotone class carries
exactly popcount's information and not one bit more. That is why B′ stays retired: `Q` cannot be a
*sharper* port quantity than the popcount it re-encodes.

**Three honest nits, all in the gate summary.** (i) `bp144_Q_not_count_free` (`:242`) is the
`∀`-closure of `:225` proved by `intro; exact …`, so **15 print rows carry 14 statements** — the
coverage number is true and the independence claim is not. (ii) The **name** promises a negative
("not count-free") and the **content** delivers an affirmative `∀`-closure; a later reader will
misquote it from the name alone. (iii) `bp144_popcount_eq_totalLeft` itself "restates" BP71's
`totalLeft_eq_black_count` in the file's own words (`:137`–`:141`), so what is new is the
**composition**, not the ingredient.

**Ratio and axioms.** 296 lines, 15 theorems, **15/15**, 0 private, 0 `def:Prop`, `EXIT=0`.
**3 rows axiom-free** (the three witnesses `:262`/`:267`/`:272`), 2 `[propext]`, 10
`[propext, Quot.sound]`, **no `choice`**. Non-vacuity at both ends: `Q = 5` with popcount 0 and
`Q = −5` with popcount 5, both by `[]`-axiom `decide`, so the iff is not vacuous at either extreme.

### 2.5 `[S103]` — the measured parity becomes a theorem, one residue class wide

**Established.** `s103_right4_eq_id` (`:86`) and `s103_iter_mul4` (`:90`) are the period-4
skeleton; `s103_dirOf_mod4` (`:100`) uses the division algorithm plus `omega`;
`s103_dirOf_north_iff` (`:112`) is a four-way `% 4` split; `s103_heading_north_iff` (`:131`)
rewrites with `[S100]`'s `s100_wordTrace_snd_eq_dirOf`; and the headline
`s103_candidateGeom_popcount_even` (`:142`) extracts the heading conjunct from
`s100_candidateGeom_eq_heading_and_rest` with `Bool.and_eq_true`, recovers
`(wordTrace w P).2 = .north` by `of_decide_eq_true`, applies `:131` and closes with `omega` under
`hP : P % 4 = 0`. Four modules' facts meet here; nothing is assumed. The contrapositive decision
rule is `s103_odd_weight_not_candidateGeom` (`:161`).

**What it settles and what it does not.** S101 *measured* 1,444/1,444 even with 0 odd; this file
*proves* the conditional in general form (`P % 4 = 0`, not only `P = 24`). It is stated for
`candidateGeom`, **not** for `prunePrefix`; because `[S100]`:194 proves
`prunePrefix P k w = headingConj && driftConj && phaseConj` **by `rfl`**, the `prunePrefix` version
is a two-`Bool.and_eq_true` corollary — cheap, available, and **deliberately not written**, so that
no future round can claim this file proved it (§7 U7).

**Both witnesses, and the second one is the honest one.** `s103_even_weight_candidateGeom_witness`
(`:198`) : `(24, S87.maskWord 0x2842)`, count 4 (even), `candidateGeom = true`.
`s103_even_weight_not_candidateGeom_witness` (`:209`) : `(24, fun _ => false)`, count **0** (even),
`candidateGeom = false` — parity is **necessary, not sufficient**, and the file blocks the misreading
its own title invites.

**Ratio and axioms.** 236 lines, 14 theorems, **14/14**, 0 private, 0 `def:Prop`, `EXIT=0`.
**6 rows axiom-free** — `:86`, `:90`, `:176`, `:188`, `:193`, `:209` — 3 `[propext]`, 5
`[propext, Quot.sound]`, **no `choice`**, and no inherited row: every row is this file's own
reasoning. (The round-30 dispatch text says 4; the archived log and the archive's own `SUMMARY.md`
both say **6**. §6 L4.)

### 2.6 `[S104]` — the algebra of meet-in-the-middle, and not the algorithm

**Established.** The rotation layer: `s104_rot90/180/270` (`:94`–`:100`), `s104_rotPoint`
(`:103`), `s104_rotDir` (`:106`), `s104_dirOf` (`:109`); `s104_rotPoint_1/2` are `rfl` (`:120`,
`:121`), `_3` is `cases`/`rfl` (`:122`); `s104_right3_eq_left` (`:132`); `s104_move_rotate`
(`:173`) and `s104_move_add` (`:184`) are the movement lemmas; `s104_rot90_add` (`:191`) is
`simp [Int.neg_add]`; `s104_rot_add` (`:199`) is a genuine `induction θ` built on it;
`s104_rot_comp` (`:210`) is `s104_iter_add` then `s104_iter_comm`.

The two headline splits, in the file's own shapes:

```
s104_trace_split (w) (m n) :
  wordTrace w (m+n) = (addPoint (wordTrace w m).1 (rotPoint (m + 2*countTrue w m) (wordTrace (shift w m) n).1),
                       rotDir  (m + 2*countTrue w m) (wordTrace (shift w m) n).2)     -- :353

s104_drift_split (w) (m n) :
  (wordTrace w (m+n)).1 = addPoint (wordTrace w m).1 (rotPoint (m + 2*countTrue w m) (wordTrace (shift w m) n).1)  -- :412
```

The proof is a `calc` through four independent lemmas — `s104_wordTrace_eq_from` (`:300`),
`s104_wordTraceFrom_split` (`:310`), `s104_wordTraceFrom_rotate` (`:324`), `s104_rotDir_dirOf`
(`:224`) — plus `Nat.add_comm`, not a restatement.

**The disclosed downgrade.** `s104_rot_add` (`:199`) is `[propext]`, **not** `[]`, and the file says
why at the point of use (`:195`–`:198`): the `θ ≥ 1` step needs `s104_rot90_add`, which needs
`Int.neg_add`, whose stdlib proof goes through `omega` and therefore `propext`. A disclosed
`[propext]` is worth more than a claimed `[]`.

**Ratio and axioms.** 508 lines, 39 theorems, **39/39**, 0 private, 0 `def:Prop`, `EXIT=0`.
Axioms: **20 × `[]`**, 8 × `[propext]`, 11 × `[propext, Quot.sound]`, **no `choice`**.

**Ceiling, stated at the top because it is the whole `DOES-NOT-LICENSE`.** The split law is the
**algebraic precondition** of MITM. It does **not** shrink `2^24`: a compact representation of the
half-word feasible set is still missing, and until one is proved nothing follows about
`survivorComplete 24 12`, `no_consistent_word_24` or `ConsistentWord 24 w` (§4.2, §7 U8).

### 2.7 `[R140]` — a four-word dictionary, a tight window, and `309` that is not `306`

**Established, with the dictionary first because it is the whole story.**
`abbrev W : Nat := 14` (`:104`), `abbrev B : Nat := 3` (`:107`),
`def words : List State := [blank, sb, tb, tbd]` (`:122`) — **four** reference boards, the docstring
at `:120`–`:121` saying `This is *not* ∀ s : State`. `wordGateDec` (`:126`) is
`(List.range (W+1)).all (fun N => decide (rUsedUpTo w N ≤ B))`; `windowGateDec` (`:131`) is
`words.all wordGateDec`; `wordGateDec_iff` (`:142`) bridges the `Bool` matrix to the `Prop` `∀ N ≤ W`
form by `List.all_eq_true`/`List.mem_range`. Then `r140_window_gate` (`:191`) :
`∀ (w : State), w ∈ words → ∀ N, N ≤ W → rUsedUpTo w N ≤ B`, proved by `rcases` on the four
membership cases.

**Sharpness and non-vacuity, both kernel.** `r140_window_sharp` (`:218`) :
`rUsedUpTo blank (W+1) = 4 ∧ 3 < rUsedUpTo blank (W+1)` — so `W` cannot go to 15 **for this
dictionary**; `r140_window_not_extend` (`:227`) is the explicit locality statement;
`r140_window_nonvacuous` (`:244`) : `rUsedUpTo sb 14 = 3 ∧ 14 ≤ W` — the bound `3` is **attained by
a non-blank word**, so the gate is not the vacuous `∀`-style truth; `…_exists` (`:250`) packs it as
an `∃`; `r140_window_master` (`:263`) is the conjunction.

**The mechanical path, and why the chunk size is stated.** 4 words × 15 horizons = **60** kernel
decisions, all inside `decide`; the lane measures ~1.05 GB peak and 3.1 s warm at `-M1536`. That is
a *measurement*, not the fixed "24" of §3c, and it is recorded with the memory bound attached.

**Ratio and axioms.** 306 lines, 12 theorems, **12/12**, 0 private, 0 `def:Prop`, `EXIT=0`.
**7 rows axiom-free**, 1 `[propext]`, 4 `[propext, Quot.sound]`, **no `choice`**. `rUsedUpTo` is
Round 69's own definition, not a renamed copy.

**The clerical defect.** `Round140RankUsedFiniteWindowGate.summary`:7 says `lines: 309`; `wc -l` on
the file at the md5 the same summary records (`746740c5…`) is **306**. Same class as round 29's
1,470-vs-1,483 (§6 L5); the digest matches, the line count does not, so a reader cannot detect the
drift by digest.

### 2.8 `[DELTA2]` — the paper that corrected four records and mis-counted one denominator

**Established.** `[DELTA2]` (817 lines, `cc3f6655`) carries round 29 in this skeleton: scope tags,
a citation key with md5/lines/thm/prints/`def:Prop`, a license/does-not-license pair per lane, four
methods rules, a route ledger, a Daytona section, **eleven** `LEAD-PROSE-CORRECTIONS` (L1–L11), a
twelve-row UNVERIFIED register, and a one-sentence §9.

**The four corrections it made to round-29 Lead records, re-checked here from bytes:**

| its claim | how I re-checked it at this snapshot | result |
| :--- | :--- | :--- |
| `GATE_TOOL=` is on **5 of 7** round-29 summaries | `grep -c GATE_TOOL research/gate-logs-2026-12-10-round29/*.summary` | **5/7** — confirmed; `BP143`, `CI93` lack it |
| `fam17_witness_census_round29.py` is **1,483** lines, not 1,470 | `wc -l` on `d4bdce93…` | **1,483** — confirmed |
| `[A296]` has **18** `#print axioms` rows (17 theorems + 1 printed `def:Prop`), so `PRINT_ROWS=17` under-counts | `grep -c '^#print axioms' A296…lean` | **18** — confirmed |
| `0xe75f6f` is the max-**popcount** survivor; the max **value** is `0xffc108` | read `[DELTA2]` §2.2/§8.6 and `[S101]`:716/:725 | consistent; both masks are in `[S93]`'s list |

**Its own clerical error.** §6 L1 says "of the **14** `GATE_VERDICT=` lines in
`research/gate-logs-2026-12-10-round28/*.summary`, **8** are exactly `PASS`". The archive holds
**14 files** but only **13** `GATE_VERDICT=` lines — `CaseI91SeventeenthFamilyClasses.PRE_SPLIT_
0249_FAILURE.summary` carries **0**. The substance survives (`8` exact `PASS`, `7` of them before
`S99`: `A295`, `B149`, `CaseI91`, `CaseI91b`, `CI92`, `S95`, `S96`), the denominator does not. That
is §6 L7, and it is the same error class the file itself wrote L6 about: a count that mixes a file
count with a line count.

**Tier: paper.** No ratio. Its claims are about other files' bytes, which is exactly the tier that
needs an UNVERIFIED register — and exactly the tier where a denominator typo is citable.

---

## 3. Methods: five rules round 30 added or re-taught

### 3(a) A verdict token that changes spelling makes every downstream count un-runnable

**The defect.** Round 28 and round 29 wrote `GATE_VERDICT=PASS` into each `.summary`; delta 2's
§6 L1 and §8.5 counted those lines. Round 30's nine summaries contain **zero** `GATE_VERDICT=`
lines (`grep -h 'GATE_VERDICT=' …/*.summary` → exit 1) and express the same information as
free text — `VERDICT: PASS` seven times and `VERDICT: PASS_PARTIAL` once. The tool's own batch file
still emits `GATE_VERDICT=` — but as an **aggregate**, not per module.

**The rule.** A gate verdict must be emitted on a stable, machine-readable key (`MODULE_VERDICT=`
per module, `GATE_VERDICT=` for the aggregate) **and** mirrored in the `.summary`, so that a
cross-round count is a `grep`, not a reading. Round 30's per-module ground truth is the tool's
`MODULE_VERDICT=` block plus the free-text `VERDICT:` in each summary; both are archived, so the
round is auditable — but a reader who re-runs delta 2's §6 L1 method on round 30 gets **0 rows and
no error**, which is how a silent zero enters a table.

### 3(b) `MISSING` is not absence — a selector that encodes a guess

**The defect.** `[GATE30]`'s `--expect-absent` list holds six filenames, five of which name
**files that exist under other names**:

| name in the tool's table | the module that actually exists |
| :--- | :--- |
| `S103BotLayerFluxWitness` | `S103SurvivorPopcountParity` |
| `S104SubwordTransport` | `S104TraceDriftConcatSplit` |
| `S105ResidualFluxBudget` | `S105BotPhaseWordIndependence` |
| `BP144NonMonotoneMonotoneGap` | `BP144TurnAnglePopcountIdentity` |
| `A297CutFreeRankDefect` | `A297CutFreeDensityThreePoints` |
| `Round140RankOneOddSeparationGate` | (none — never dispatched) |

The brief gave the lane only the **prefixes** `S103`/`S104`/`S105`/`BP144`/`A297`/`Round140`; the
tool completed them by pattern. `GATE_TOOL_ROUND30_LEAD_RUN.txt` therefore prints
`MODULE_VERDICT=… MISSING` six times and `missing=6` in the aggregate, while five of the six are on
disk. `GATE_TOOL_ROUND30_LEAD_GATE.md` calls it "`SELFTEST_ENCODES_ARTIFACT` relocated into a
filename table" and refuses to edit the frozen tool (its md5 is cited inside its own doc).

**The rule.** Every selector path is **copied from the dispatch table**, never completed from a
prefix; and `MISSING` must be rendered as *"no file at this path"*, never as *"the module does not
exist"*. This is the third appearance of the selector-encodes-a-guess class in this campaign, which
is why it is a rule and not a fix.

### 3(c) A line count must be re-derivable from the digest beside it

**Recurrence.** Round 29: `fam17_witness_census_round29.py` recorded as 1,470 at md5 `d4bdce93…`,
`wc -l` **1,483**. Round 30: `Round140RankUsedFiniteWindowGate` recorded as `lines: 309` at md5
`746740c5…`, `wc -l` **306**. Twice in two rounds, the same shape: the md5 is right, the line count
is stale, and a digest check cannot see it.

**The rule.** A summary that prints a line count prints it **from the same `stat`/`wc` pass that
produced the md5**, and any table citing it re-derives it. `[DELTA2]` §8.6 codified this; round 30
shows codification is not enforcement, so the gate tool's class S (md5 **and** line count vs the
file) is the only mechanism that has ever caught it — and `Round140`'s summary is the one that got
away, because nothing compares a `.summary`'s line count to its own file unless the tool is run on
it.

### 3(d) `zero-axiom` is a `grep`, not a recollection

**The defect.** Round 30's dispatch text says `[S103]` has **4** rows with `0 axiom`. The archived
log has **6** (`:86`, `:90`, `:176`, `:188`, `:193`, `:209` print `does not depend on any axioms`),
and the round-30 archive's own `SUMMARY.md` index prints `zero-axiom = 6` for that module. The same
index carries the reason the count is easy to lose: `printed` counts **both** output forms
(`depends on axioms:` and `does not depend on any axioms`), so a bare
`grep 'depends on axioms' | wc -l` under-counts `zero-axiom` by the axiom-free rows.

**The rule.** `zero-axiom = grep -c 'does not depend on any axioms'`; `printed = grep -c 'axioms'`;
`total = printed`; and the two numbers are reported together, because either one alone is a trap.
Every `[]` count in §0.2 and §2 was taken this way.

### 3(e) Coverage cannot see a definitional theorem — the `PASS`/`PASS_PARTIAL` split is the Lead's

**The defect class.** `[S105]`'s headline is `unfold; rw [h]` and cannot fail; the tool prints
`PASS` on those bytes (11/11, 0 private, 0 `def:Prop`, no forbidden token) and the Lead prints
`PASS_PARTIAL`. Both are correct, and `GATE_TOOL_ROUND30_LEAD_GATE.md` states the boundary again:
the tool "cannot see a false theorem, a theorem that was never written, a stale imported `.olean`,
or a **definitional restatement**".

**The rule.** A `PASS` licenses the sentence *"the kernel accepted these bytes at this md5 with
these axiom rows and a print row for every theorem and every `def : Prop`"* and nothing else. The
quality of a row — definitional, `decide`, induction, composition — is a **second axis** that a
human gate records as `PASS` / `PASS_PARTIAL` with a reason. Round 30's spread on that axis is
wide: `[S105]` partial (definitional headline), the other six pass (of which `[S103]`, `[S104]`,
`[BP144]` are compositions and `[R140]` is a 60-decision `decide` matrix).

---

## 4. The route ledger, updated

### 4.1 Front A — three points, and the plateau loses its base

Round 29 relocated Front A from "not statable" to "statable at `L = 10`". Round 30 measures three
points and, in doing so, **removes the sentence that made the plateau look like a law**:

> at `n = 5`: **48/64** at `L = 6`, **172/256** at `L = 8`, **688/1024** at `L = 10`
> (`[A297]`:51, `:66`, `:74`; `L = 10` reused from `[A296]`). Density `3/4`, then `43/64`, then
> `43/64`.

`43/64` is therefore a **two-point plateau** (`L = 8, 10`), not a law from `L = 6`. The recurrence
`43·2^(L-6)` is arithmetically satisfied at `L = 8` and `L = 10` **by construction** — it was fitted
to them — and its base value at `L = 6` is the kernel-refuted `43` instead of `48`. No `∀` even-`L`
statement exists; the file says so (`[A297]`:77–`:80`) and states three points jointly.

What survives, and it is worth having:

* the direction of the `Nat` threshold is now **correct and two-sided**: `688 ≤ C^10 → 2 ≤ C`
  (`:102`), `688 ≤ 2^10` (`:113`), `¬ (688 ≤ 1^10)` (`:117`). Round 29's brief warned that the
  tempting direction (`C < 2` is false) could be "proved backwards"; the lane proved the `Nat`
  shadow and nothing more;
* the correction is confirmed on **two stacks** — kernel `decide` and `[A297PY]`'s from-scratch
  Python re-implementation (`evOd`/`toBlock`/`MatchAt`, 48 lines) — which is the strongest form of
  agreement this campaign has for a count;
* non-vacuity at `L = 6` in both directions (`:123`, `:131`).

**Relocation, not closure.** All three points are the same naive transport; a richer word→block
map is untouched and unrefuted; `C < 2` remains open as a counting/entropy question (§7 U5).

### 4.2 Front B — one conjunct as a theorem, one algebra, still exponential

Two lanes, blind to each other, and the import graph shows it: `[S103]` imports `S100` (and reaches
`S87` through it), `[S104]` imports `S96`, and neither imports the other.

* **`[S103]` [K].** Under `P % 4 = 0`, `candidateGeom P w = true` **forces** even `countTrue`
  (`:142`). This is the composition round 29 named as `s100_survivor_popcount_even` and did not
  have: `[S100]`'s heading normal form + its `rfl` conjunct split + a period-4 lemma. S101's
  1,444/1,444 measurement is now explained by a theorem, and the two words "measured" and "proved"
  no longer have to be kept apart **for `candidateGeom`**.
* **`[S104]` [K].** The split law `wordTrace (m+n) = (p1 + R(θ1)p2, R(θ1)d2)` (`:353`) with
  `θ1 = 90°(m + 2c1)`, plus `rot`-over-`addPoint` (`:199`) and `rot`-composition (`:210`). This is
  the meet-in-the-middle algebra the campaign did not have.

**What this does not do.**

1. The **`prunePrefix`** version of `[S103]`'s theorem is a two-`Bool.and_eq_true` corollary of
   `[S100]`:194 and is **not written** (§7 U7). Until it is, "the pruner's heading test rejects odd
   weight" is a one-step derivation, not a theorem.
2. Drift and phase stay positional, so the `2^24` enumeration is still exponential: a constant
   factor is removed (the odd-weight half is pre-filtered at even `P`), not the exponential.
3. `[S104]` gives the **algebra** of MITM and no compact representation of the half-word feasible
   set. Without it the split law is an identity, not an algorithm (§7 U8).
4. `S87.survivorComplete 24 12`, `s93_no_consistent_word_24` and `¬ ConsistentWord 24 w` remain
   **OPEN** and are untouched by both files.
5. Parity is necessary and **not** sufficient — the all-false word at `P = 24` has even popcount and
   fails `candidateGeom` (`:209`).

### 4.3 Front B′ — the identity is proved, and proving it retires the front harder

`[BP144]`:161 makes `Q = N − 2·popcount` a theorem, closing delta 2's U8. `[BP144]`:225 then makes
the **mutual determination** a theorem: `Q w = Q w' ↔ popcount w = popcount w'`. Two consequences,
in opposite directions:

* **positive for the record:** the quantity BP143 carried in a docstring is now kernel content, and
  its extremes are characterised (`:184`, `:198`, `:213`) with `[]`-axiom witnesses at both ends;
* **negative for the front:** `Q` is an injective linear re-encoding of the popcount, so it carries
  **exactly** popcount's information. A port quantity that is supposed to *discriminate* better than
  the popcount cannot be `Q`. Front B′ stays retired, and round 30 retires it with a theorem rather
  than a paragraph.

> The admissible non-monotone class is inhabited (`[BP143]`:169, `:178`), bounded and attained
> (`:188`, `:200`, `:212`, `:218`), and now known to be **information-equivalent to the popcount**
> (`[BP144]`:225). No `o(N)` bound, no `tailVoltageSlack`/midpoint/highway consequence follows; the
> `±N` bound remains the trivial `±1`-random-walk bound.

One caveat that must travel with the count: `bp144_Q_not_count_free` (`:242`) is the `∀`-closure of
`:225` under a new name, so `15/15` is **15 rows and 14 statements**, and the name reads like a
negative claim while the content is affirmative.

### 4.4 Front C — a tight finite window over four boards, and `N = 9` still open

`[R140]` proves `rUsedUpTo w N ≤ 3` for `N ≤ 14` over the four-word dictionary
`[blank, sb, tb, tbd]` (`:191`), tight at `N = 15` (`blank` reaches 4, `:218`), attained by a
non-blank word at `N = 14` (`:244`), with the non-extension stated as a theorem (`:227`).

The sentences this does **not** license are the ones a reader will want:

* it is **not** `∀ s : State` — the file says so at `:120`–`:121`, and `r140_window_not_extend` is
  the explicit locality statement rather than a silent restriction;
* it does **not** discharge the campaign's `rUsedUpTo ≤ 3` obligation; it inhabits that obligation
  at one tight finite window over one four-element dictionary;
* it says **nothing** about the `N = 9` corridor cell. `Round139RankOneRungNine` was **never
  installed** (no file, no summary; §6 L3, §7 U1), so Front C's state at this digest is unchanged
  from round 29's: `[R138]` eliminates `N = 8` twice, the productive direction of even separation is
  `[R137]`'s open `r137_unicyclic_revisit_le_one_open`, and the `N = 9` cell is neither inhabited nor
  excluded.

### 4.5 Front D — family 17: 3 of 72 kernel-inhabited, 69 on evidence

`[CI92]` gave `E/b1/r1` an `∃` at `(4,35,false)`; `[CI93]` gave `N/b3/B` an `∃` at `(5,123,true)`;
`[CI94]` gives `W/b2/A_m-1` an `∃` at `(5,79,false)` (§2.1). So:

> **family 17 is 72/72 printable and 3/72 kernel-inhabited**; the other 69 rest on `[F9C30]`'s
> `[E]` rows, and `cap86` is BFS-derived, not proved.

The structural point worth more than the count: `[F9C30]`'s `WEAK=0 DEAD=0`, `CLAUSE_MATCH=72/72`,
`THIRD_PATH=72/72`, `SOURCE_REPLAY=72/72` and the `(count = 0 ∧ t ≥ 4) ↔ t = 4` mechanism certificate
over `t = 4..200` say **exactly two** classes are empty at `t = 4`: `N/b3/B#18` and `W/b2/A_m-1#16`.
Both now have kernel `∃`. So the two inhabitants are not a sampling of the easy cells — they are the
two cells the arithmetic singles out, and that is the only reason the `2 → 3` step is information.

No assembly obligation is touched: `case91_step_open`, the drift bound and the `q = 7`
linear-excess bound are all still open, and `cap86` remains evidence.

---

## 5. Daytona: the eighth consecutive round with no new data

`find research/daytona-2026-12-08 -type f -printf '%TY-%Tm-%Td %TH:%TM %p\n' | sort -r | head`
returns `SUMMARY.md` first at **2026-12-09 23:01** (md5 `1eceb379…`, 487 lines, 35,440 B — the same
bytes delta 1 and delta 2 measured), then `DAYTONA_CROSSCHECK_ROUND23.md` at 22:56, `…ROUND22.md`
22:23, `…ROUND21.md` 21:07, `…ROUND20.md` 20:05 — so the newest artifact has not moved for more
than **ten hours** and an **eighth** consecutive round, and a machine that has stopped
producing is not a result: its last write is the boundary of the record, not evidence about the ant.

Not citable for (fragments, not sentences): "no highway of period `P` exists"; "`P = 104` has a
verdict"; "the box is alive". The standing grade is `\SAT` — six box-relative UNSAT verdicts with no
retained LRAT/LPR certificate, one `s UNKNOWN` at 85,619 s, eight jobs without a verdict
(`sat_results.log`, 3,017 B, 2026-12-08 23:44; unchanged since).

---

## 6. LEAD-PROSE-CORRECTIONS（散文纠错表）

Every row is a place where round-30 prose and the bytes disagree. The bytes win. `found` names the
reader who caught it; **F10-3** marks rows found while writing this file.

| # | 原句 (as written) | 错在哪 | 更正 | 谁发现的 |
| :-: | :--- | :--- | :--- | :--- |
| L1 | "the measured cut-free density is `43/64 ≈ 0.672` at **every even `L ≥ 6`**" (`[A296]`:19–`:21`, repeated in the round-29 acceptance and in `[DELTA2]` §4.1) | **false at `L = 6`**: the kernel value is `48/64 = 3/4` (`[A297]`:51) and `a297_L6_not_43` (`:57`) refutes `43` at that instance. `[A297PY]` reproduces 48 from a from-scratch Python transport | density is `3/4` at `L = 6` and `43/64` at `L = 8, 10`; `43/64` is a **two-point plateau**, not a law from `L = 6` | A297 lane; Lead re-verified in `A297CutFreeDensityThreePoints.summary`:32–:42; re-confirmed **F10-3** |
| L2 | "the *measured* counts (`L = 6, 8, 10` → `43, 172, 688`, i.e. `43·2^(L-6)`)" (`[A296]`:243–`:244`) | the recurrence is a **two-point fit with a fabricated base**: `172 = 43·4` and `688 = 43·16` hold, so the law is satisfied at `L = 8, 10` **by construction**, and it has no true instance at `L = 6`. `43` is the reduced numerator of `172/256 = 688/1024 = 43/64`, not a count | quote the three points `48, 172, 688` as joint theorems (`[A297]`:81, `:92`); no `∀` even-`L` statement exists, and `43·2^(L-6)` must not be written as a law | **F10-3** (manufacturing path from `A297…summary`:44–:50) |
| L3 | `Round139RankOneRungNine` is a round-29/30 corridor lane whose result can be counted | **never installed**: `find . -name '*Round139*' -o -name '*R139*'` returns **nothing**, `scratch-codex/persist-c/` holds no `Round139*`, and no round-29 or round-30 `.summary` names it. The only trace is a `/tmp` probe and/or a running `lean`, which is a process, not an artifact | **it counts in no lane** — no ratio, no tier, no `N = 9` claim. The only true sentence is procedural: "there is no installed artifact at this snapshot". If it lands, it lands with its own `.summary` | round-30 Lead (recorded); re-verified **F10-3** |
| L4 | "`[S103]` … 4 条 `0 axiom`" (round-30 dispatch record) | the archived log has **6** rows printing `does not depend on any axioms` (`:86`, `:90`, `:176`, `:188`, `:193`, `:209`), and the round-30 archive's own `SUMMARY.md` index prints `zero-axiom = 6` for that module | **6**, not 4. The count is `grep -c 'does not depend on any axioms'`, never a recollection (§3d) | **F10-3** |
| L5 | "`lines: 309`" (`Round140RankUsedFiniteWindowGate.summary`:7) | `wc -l` on the file at the md5 the same summary records (`746740c5…`) is **306**; the digest matches, so the drift is invisible to a digest check | **306** lines, 13,180 B, `746740c5…`. Same class as round 29's 1,470-vs-1,483 (§3c) | **F10-3** |
| L6 | the round-30 batch's `MISSING=6` and `MODULE_VERDICT=… MISSING` (six rows in `GATE_TOOL_ROUND30_LEAD_RUN.txt`) | five of the six names are **fabricated completions of a prefix**: the files exist as `S103SurvivorPopcountParity`, `S104TraceDriftConcatSplit`, `S105BotPhaseWordIndependence`, `BP144TurnAnglePopcountIdentity`, `A297CutFreeDensityThreePoints`; the sixth (`Round140RankOneOddSeparationGate`) was never dispatched | `MISSING` = "no file at this path", never "the module does not exist". The aggregate's `missing=6` is an artifact of the guess table, not of the repository (§3b, §7 U13) | round-30 Lead F8 gate (`GATE_TOOL_ROUND30_LEAD_GATE.md`); scope re-derived **F10-3** |
| L7 | "of the **14** `GATE_VERDICT=` lines in `research/gate-logs-2026-12-10-round28/*.summary`, **8** are exactly `PASS`" (`[DELTA2]` §6 L1) | the archive holds **14 files** but **13** `GATE_VERDICT=` lines (`CaseI91SeventeenthFamilyClasses.PRE_SPLIT_0249_FAILURE.summary` has 0). A file count and a line count were mixed | **13** lines across **14** files; `8` exact `PASS`, `7` of them before `S99` (`A295`, `B149`, `CaseI91`, `CaseI91b`, `CI92`, `S95`, `S96`). The substance of L1/L9 survives, the denominator does not | **F10-3** |
| L8 | "`BP144` … 15/15" read as fifteen independent theorems (`BP144TurnAnglePopcountIdentity.summary`) | `bp144_Q_not_count_free` (`:242`) is the `∀`-closure of `bp144_Q_iff_popcount` (`:225`), proved by `intro; exact …`; **two of 15 rows are one statement**, and the name promises a negative while the content is affirmative | "15 rows, 14 statements"; do not cite `bp144_Q_not_count_free` as an independent structural result | round-30 Lead (in the same summary); re-confirmed **F10-3** |
| L9 | "`[S105]`'s `s105_botPhaseCount_congr_arcMult` is the round's bot-phase result" (lane framing) | the theorem is `unfold; rw [h]` — `S102`:145 defines `botPhaseCount` as a filtered length of `arcMult`, so the statement cannot fail. The content is the `List.Perm` trio (`:131`, `:142`, `:154`) | quote the **multiset** sentence (§2.2), not the congruence; and never quote the file's "`BotOccupied` is not a function of `w`" sentence, which is a type error (`BotOccupied` takes `m`) | round-30 Lead (`S105…summary`:32–:66); re-confirmed **F10-3** |
| L10 | the Lead's `/tmp` probe values printed in `A297…summary`:52–:56 (`fresh L6 = 48`, `lib L6 = 48`, `lib L8 = 172`, `lib L10 = 688`, `n=5, L7 = 96`) | they are a `/tmp` probe, **not theorems**: the file has no `L = 7` theorem, and a probe value is `[E]` even when it agrees with the kernel | cite `48/172/688` from `[A297]`:51/:66/:74 and `[A297PY]`; `L7 = 96` is `[E]`, uncited in any front claim | **F10-3** |

**Pattern, stated once so it is not relearned.** Six of the ten (L1, L2, L4, L5, L7, L10) are
**arithmetic or count errors on a real artifact** — the mathematics survived, the number did not.
Two (L6, L9) are **framing**: a filename table and a definitional theorem described as content. One
(L3) is **absence miscounted as presence**, which is the only one of the ten that no byte could ever
have supported. One (L8) is **coverage mistaken for independence**. None is a false theorem inside
the kernel — L1/L2 are false sentences *about* kernel facts, and the kernel is what refuted them.

---

## 7. UNVERIFIED 登记表

Nothing below is used as a premise above. Each row names the artifact that would settle it, and who
can produce it.

| # | 什么没验证 | 为什么没验证 | 谁能在什么条件下验证 |
| :-: | :--- | :--- | :--- |
| U1 | `Round139` produced anything | no `Round139*`/`*R139*` file exists anywhere in the checkout; `scratch-codex/persist-c/` holds none; a `/tmp` probe or a running `lean` is not an artifact (§6 L3) | an installed `persist-c/Round139RankOneRungNine.lean` with `EXIT=0` and a `.summary`; nothing else counts |
| U2 | `Round141` / `S106` / `S107` / `A298` / `A299` / `BP145` produced anything | dispatched this round, not returned: `find scratch-codex -name 'S106*' -o -name 'S107*' -o -name 'A298*' -o -name 'A299*' -o -name 'BP145*' -o -name '*Round141*'` returns **nothing** at this snapshot | six `.summary` files with md5s; the next gate run |
| U3 | `cap86` really bounds family 17's class width | `[CI94]`'s own header and `[F9C30]` both say BFS-derived; the bound is a measured upward scan, not a theorem | a `def cap86` plus a kernel proof of the bound it is used as (needs a step/drift lemma); the F9 or P7 lane |
| U4 | 69 of the 72 census rows | `[F9-30]` declares `TIER: EVIDENCE`; `INHABITED=72/72` is a census claim and an inhabitant found this way is **never** a kernel `∃`; 3 of 72 have kernel witnesses | `[CI92]`/`[CI93]`/`[CI94]`-style `∃` modules for the remaining 69 |
| U5 | `C ≥ 688^(1/10) = 1.9221` (real-valued) | only its `Nat` shadow is proved: `688 ≤ C^10 → 2 ≤ C` (`[A297]`:102) plus `:113`/`:117`. No `Real` statement exists in the file, and I ran no Lean | a `Real.rpow` version, or an explicit statement that the `Nat` form is all the campaign will use |
| U6 | the `prunePrefix` parity corollary | `[S103]` proves the `candidateGeom` form only; the `prunePrefix` form is a two-`Bool.and_eq_true` corollary of `[S100]`:194, "available, cheap, and NOT yet written" (its own gate summary) | one printed theorem in a round-31 module, with an axiom row |
| U7 | meet-in-the-middle is feasible | `[S104]` proves the **algebraic precondition** and nothing about a compact half-word feasible set; no search-bound is proved or measured | a representation theorem plus a size bound for the half-word set; P2 successor |
| U8 | `∀ s : State, rUsedUpTo s N ≤ 3` | `[R140]` quantifies over `w ∈ [blank, sb, tb, tbd]` only, and says so (`:120`–`:121`); the general form is untouched | a module that quantifies over `State` or over a proved-complete word class; Front C |
| U9 | whether the Daytona box is still provisioned | a directory tree cannot say; its newest file is 10 h old and 8 rounds stale (§5) | a fresh `SUMMARY.md` with a newer mtime, or a recorded `\SAT`-grade run |
| U10 | a single canonical digest for the F9 census report | `[F9C30]`'s own note: its stdout prints the cwd, so the Lead's run (`971492d0…`, from `/tmp/f9run`) and the lane's (`2c5e658d…`) differ **by construction** | a digest computed over cwd-normalised output, or an explicit "digest is only comparable per-cwd" note in the report's own header |
| U11 | the six `MISSING` names were ever files | no evidence either way: the tool's table is a guess, and the tool's md5 is frozen by its own doc so the fix is a round-31 edit (§3b) | `git log --diff-filter=D -- '*S103BotLayerFluxWitness*'` etc. returning empty, plus the round-31 table replacement |
| U12 | 14 vs 15 statements in `[BP144]` | `bp144_Q_not_count_free` is a `∀`-closure of `bp144_Q_iff_popcount`; whether the campaign counts rows or statements is an editorial decision I cannot settle from bytes | a campaign convention (rows vs statements) recorded in `[STATE]`, then applied to all modules |
| U13 | the round-30 gate tool's own re-grade of the five late modules | I read `SUMMARY.md`'s claim `GATE_VERDICT=ALL_PASS, all_pass=5 … missing=0` for `--modules <the five>` and did not run `[GATE30]` | `python3 scripts/gate_round30.py --modules <the five real paths> --archive /tmp/…`, archived; anyone with a shell |

**Explicitly not done, and therefore not claimed:** I compiled nothing, so **no** statement in this
file is a new kernel result; every `[K]` above is a citation of a row someone else's gate printed.
**Re-read this file when** `[A297]`'s three points are extended to a fourth (`L = 12` would test
`43·4^?` for the first time), when the `prunePrefix` corollary lands (U6), when `[R140]`'s dictionary
grows past four words (U8), and when `Round139`/`Round141` install (U1, U2).

---

## 8. Provenance appendix — full digests, so two same-named artifacts cannot be confused

Measured `2026-12-10 09:5x` with `md5sum`, `stat -c %s`, `wc -l`, `stat -c %y`.

### 8.1 Round-30 modules (the seven lanes that produced a `.lean`)

| key | md5 (full) | bytes | lines | mtime |
| :--- | :--- | ---: | ---: | :--- |
| `[CI94]` | `a8d864d9332d27d34acbaf7be469bb85` | 6,816 | 170 | 2026-12-10 08:52 |
| `[S105]` | `d0baa9e4302f732ac17428c20acce790` | 10,079 | 212 | 2026-12-10 08:59 |
| `[A297]` | `36008f94bb33fa2f463b72dd4c586057` | 6,518 | 155 | 2026-12-10 09:00 |
| `[BP144]` | `8869aef73303c306bbcbf9022b6649ec` | 14,195 | 296 | 2026-12-10 09:00 |
| `[S103]` | `a066a87d5887b4ff65a872339f8cfa79` | 10,612 | 236 | 2026-12-10 09:01 |
| `[S104]` | `2831c47e8aefbb990028f88e9f826a7c` | 22,998 | 508 | 2026-12-10 09:03 |
| `[R140]` | `746740c5a4a2e546ad26976b15916b83` | 13,180 | **306** (summary says 309) | 2026-12-10 09:03 |

### 8.2 Round-30 gate archive — `research/gate-logs-2026-12-10-round30/`

The directory grew from **19** to **21** files while this document was being written
(`SUMMARY.md`, `A297_independent_python_check.py`); both are included below at their measured
digests.

| key | md5 (full) | bytes | lines |
| :--- | :--- | ---: | ---: |
| `A297CutFreeDensityThreePoints.summary` | `bbaafbc5bf10a064007aedb7d10ff00c` | 4,463 | 85 |
| `A297CutFreeDensityThreePoints.lean.log` | `1cee0e8346db8bc75e49c592b2836a24` | 842 | 11 |
| `A297_independent_python_check.py` | `534546678b443e0d208b0ec5e966c506` | 1,436 | 48 |
| `BP144TurnAnglePopcountIdentity.summary` | `275a5715eaec16dbdb2bf4acf2bcdab3` | 3,885 | 78 |
| `BP144TurnAnglePopcountIdentity.lean.log` | `f00a041592948552ca554091e0e69fbf` | 1,207 | 15 |
| `CaseI94ThirdFamilyWitness.summary` | `2367c62545ca4edc34c327ce9f2984b6` | 3,904 | 70 |
| `CaseI94ThirdFamilyWitness.lean.log` | `fe7d87c01983369ede8d865ade5dcd71` | 702 | 9 |
| `F9_CENSUS_ROUND30.summary` | `a3db14ff75291bfe8dc085c55cdb10af` | 3,411 | 56 |
| `F9_CENSUS_ROUND30_LEAD_RUN.txt` | `971492d0c7218f1ac5d06b7cd2d71d26` | 41,938 | 609 |
| `GATE_TOOL_ROUND30_LEAD_GATE.md` | `7821731e4a4b1cacdf3931e562af126c` | 5,386 | 82 |
| `GATE_TOOL_ROUND30_LEAD_RUN.txt` | `7235f652c3bc57865abfdf1789e06db2` | 12,798 | 149 |
| `Round140RankUsedFiniteWindowGate.summary` | `fe83fd9a3fff26a6bd1ca39b150f0df0` | 2,528 | 45 |
| `Round140RankUsedFiniteWindowGate.lean.log` | `1c3d34f9481d3f13145efeac94485e63` | 918 | 12 |
| `S103SurvivorPopcountParity.summary` | `ef14184e51730003fb73a4a75fb2cfdc` | 4,735 | 87 |
| `S103SurvivorPopcountParity.lane.summary` | `11a52bd9a1bc392d3e46ddd73295654d` | 1,891 | 41 |
| `S103SurvivorPopcountParity.lean.log` | `64dc439e595d542d6e2986863ddd51bc` | 1,112 | 14 |
| `S104TraceDriftConcatSplit.summary` | `e181d6a93e59aa5f3fd718e1faa5d5d9` | 2,606 | 48 |
| `S104TraceDriftConcatSplit.lean.log` | `3701bfbb602a74e5639fcfcabc117a0a` | 2,572 | 39 |
| `S105BotPhaseWordIndependence.summary` | `07b2941d3ce8b1a5dcaa162b5b883ca1` | 4,431 | 74 |
| `S105BotPhaseWordIndependence.lean.log` | `3b1d823dfd0bdeb47a5b7145866b8900` | 1,212 | 17 |
| `SUMMARY.md` (archive index) | `70fc5510d55da5697adddb24533d051f` | 2,381 | 35 |

**There is no `INDEX.*.tsv` in this archive**, unlike round 29's `INDEX.LANE-F8.tsv` (8 lines = a
header plus seven rows). The only index is `SUMMARY.md`, and it covers **five** modules (the late
gate batch), not all seven — `[CI94]` and `[S105]` were gated earlier and appear only in their own
summaries. So every ratio in §0.2/§2 is read from a per-module `.summary` or `.lean.log`, never
from an index.

### 8.3 Tools, reports and papers cited

| key | md5 (full) | bytes | lines | mtime |
| :--- | :--- | ---: | ---: | :--- |
| `[GATE30]` | `1bef5151dde4716c552a804e732f8230` | 108,082 | 2,477 | 2026-12-10 08:55 |
| `[GATE30DOC]` | `f85362fb8ad1ba91f300ea2615fe7269` | 24,298 | 425 | 2026-12-10 09:03 |
| `[F9C30]` | `b4496fa11790b186d52f000d952930f4` | 94,500 | 1,836 | 2026-12-10 09:03 |
| `[F9-30]` | `9e49cff1ff697e0922f23ab03c89174b` | 26,552 | 388 | 2026-12-10 09:05 |
| `[DELTA2]` | `cc3f665506ab1ec79a3cd08262fc8c23` | 66,384 | 817 | 2026-12-10 08:57 |
| `[STATE]` | `ce2acf331de959bcc5e3949a533283e9` | 920,826 | 6,071 | 2026-12-10 09:13 |
| `[DAYTONA]` | `1eceb379e12ad347c877b4c8de565a65` | 35,440 | 487 | 2026-12-09 23:01 |

### 8.4 Round-29 bytes re-graded or re-read by round 30 (unchanged)

| key | md5 (full) | bytes | lines | how round 30 touched it |
| :--- | :--- | ---: | ---: | :--- |
| `[S100]` | `4cf0c1270fbe8dd0d05249976296bd69` | 13,077 | 288 | `[S103]` imports it (`:144`, `:189`); tool re-graded `PASS` |
| `[S101]` | `cf9de8db3dee4d9c566e0e3bcb027a11` | 33,291 | 816 | the 1,444/1,444 measurement `[S103]` explains |
| `[S102]` | `e82d1d1272e061ab022bb0f8ff22ea10` | 13,107 | 294 | `[S105]` imports it; source byte-unchanged, only an `.olean` was built with `lean -o` |
| `[BP143]` | `8b0d5cd104f6a27571ca6ace470e06ff` | 16,364 | 335 | `[BP144]` imports it; source byte-unchanged, `.olean` via `-o` |
| `[A296]` | `356e00e71652c7ccdeda48055456dcdb` | 12,077 | 271 | `[A297]` imports it and **reuses** `a296_card_cutFree_5_10`; source byte-unchanged |
| `[CI93]` | `a0959dd611eaca3aaa8032b4d6faf615` | 6,844 | 169 | the `t = 5` pairing with `[CI94]` |
| `[S87]` | `3e8ba85f7980e20e36e8281907c432f9` | 60,717 | 2,815 | `[S103]`'s `candidateGeom`/`maskWord`, reached through `[S100]`; digest as recorded in the `S103` gate summary |

That `[A296]`'s, `[S102]`'s and `[BP143]`'s **sources** are byte-unchanged is checkable, and it
matters: round 30's imports were satisfied by generating `.olean`s with `lean -o`, **not** by
editing a source or running `lake build`. The gate tool's table records `md5_before == md5_after`
on all 13 round-29 modules it touched.

### 8.5 Re-derivation, one line each

* Ratios: `grep -cE '^(private |protected )?(theorem|lemma) ' FILE` against
  `grep -cE '^#print axioms' FILE`, never one without the other.
* `def : Prop` (arity-aware): `grep -nE '^\s*(noncomputable )?def +\w+.*: *Prop' FILE`.
* `zero-axiom`: `grep -c 'does not depend on any axioms' FILE.lean.log`;
  `printed = grep -c 'axioms' FILE.lean.log` (counts **both** forms).
* Verdicts: read `VERDICT:` in the `.summary` **and** `MODULE_VERDICT=` in the tool run; there is no
  `GATE_VERDICT=` line in any round-30 `.summary` (§3a).
* `GATE_TOOL=` presence: `grep -c 'GATE_TOOL=' research/gate-logs-2026-12-10-round30/*.summary`
  → 8 of 9; the ninth is a `.lane.summary` (§0.3).
* The `43` check: `grep -n 'a297_cutFree_count_L6\|a297_L6_not_43' A297…lean` → `:51`, `:57`; the
  independent arithmetic is `[A297PY]` (48 lines) plus "48/64 vs 172/256 vs 688/1024".
* `[A296]`'s print rows: `grep -c '^#print axioms'` = **18** against 17 theorems (the difference is
  the printed `def:Prop` at `:247`), i.e. delta 2's §6 L7 stands.
* Round-28 verdict count: `grep -h 'GATE_VERDICT=' research/gate-logs-2026-12-10-round28/*.summary |
  wc -l` → **13**; `ls …/*.summary | wc -l` → **14** (§6 L7).
* Daytona: `find research/daytona-2026-12-08 -type f -printf '%TY-%Tm-%Td %TH:%TM %p\n' | sort -r |
  head`; newest is `SUMMARY.md` at `2026-12-09 23:01`.
* Missing round-30 lanes: `find scratch-codex -name 'S106*' -o -name 'S107*' -o -name 'A298*' -o
  -name 'A299*' -o -name 'BP145*' -o -name '*Round141*'` → empty; `find . -name '*Round139*' -o
  -name '*R139*'` → empty.

---

## 9. The sentence this delta licenses

> **Round 30 bought the kernel refutation of a number the campaign had been repeating — the cut-free
> `L = 6` count is `48`, not `43`, so `43/64` is a two-point plateau at `L = 8, 10` and not a law
> from `L = 6` (`[A297]`, 11/11, `a297_L6_not_43`, cross-checked by a from-scratch Python transport
> reproducing 48/172/688) — together with the composition that turns round 29's measured
> 1,444/1,444 parity into the conditional theorem `P % 4 = 0 ∧ candidateGeom P w → popcount w` even,
> with witnesses on both sides of sufficiency (`[S103]`, 14/14, 6 rows `[]`), the second and last
> kernel `∃` for the two family-17 classes that arithmetic forces to `t = 5`, taking kernel-inhabited
> classes from 2 to 3 of 72 and closing none (`[CI94]`, 9/9, 7 rows `[]` + 2 inherited), the
> algebraic precondition of meet-in-the-middle — `rot` over `addPoint`, `rot` composition, and the
> `m + n` split of trace and drift — with no compact half-word representation yet
> (`[S104]`, 39/39, 20 rows `[]`), the multiset-not-order statement for the bot-phase count and one
> unquotable overreach about `BotOccupied` (`[S105]`, 11/11, `PASS_PARTIAL`, 8 rows `[]`), the
> docstring identity `Q = N − 2·popcount` as a theorem whose `Q`-determines-popcount form retires
> Front B′ harder rather than rescuing it (`[BP144]`, 15/15, 3 rows `[]`, 15 rows and 14 statements),
> and a tight `rUsedUpTo ≤ 3` window at `(W,B) = (14,3)` over a **four-word** dictionary with `blank`
> sharp at `N = 15`, explicitly not a `∀ s : State` bound and not a word about `N = 9`
> (`[R140]`, 12/12, 7 rows `[]`) — while closing **no** front, deciding **no** `def : Prop`
> obligation, leaving the `2^24` enumeration exponential, leaving 69 of 72 family-17 classes on the
> evidence tier with `cap86` BFS-derived, leaving `Round139`/`Round141`/`S106`/`S107`/`A298`/`A299`/
> `BP145` with no installed artifact at all, and resting on a GPU campaign whose newest file has not
> moved since `2026-12-09 23:01`, which is the eighth consecutive round in which that is true and is
> not a result.
