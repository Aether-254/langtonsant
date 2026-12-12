# Preprint v11 — Appendix R, delta 2: round 29 absorbed

**Lane:** F10, round 30 (paper / delta). **Owned file:** this one only.
**Snapshot:** `2026-12-10 08:5x +08:00`, checkout `release/v0.1-2026-12-08`.
**Predecessor:** `research/PREPRINT_V11_DELTA_V1.md` (`9df17258`, 679 lines, 49,732 B),
which absorbed round 28. This file absorbs round 29 in the same skeleton and does **not**
re-open delta 1's findings except where round 29 changed their status (§6).

**What this document is.** Ten round-29 lanes, one row each, each row carrying a **pair**: what
the result **licenses** and what it **does not license**. Two of the ten produced no module of
their own (a gate tool, a census script), one produced a paper (`delta 1`), and one produced
**nothing at all** — P6 is still compiling at this snapshot and is recorded as such rather than
as a result.

**What it is not.** Not a release, not a claim that any front is closed, not a claim that any
`def : Prop` is proved, not a claim that a census row is a kernel `∃`, and not a re-grade of
any round-28 module beyond what the round-29 tool itself printed. No `.lean` file was compiled,
built, edited or run for this document; no `lake build`; no `SingleBlackEarly`/`SingleBlackFull`;
no Codex, no Antigravity, no network.

**What I executed, and what I did not.** I ran `md5sum`, `stat`, `wc -l`, `grep`, `find`, `ls`
and **one** read-only Python parse of the mask literals in `[S93]` to recompute the popcount
histogram myself (§2.2, §8). I ran **no** Lean, **no** gate tool, **no** census script. Every
ratio, verdict and axiom row below is therefore read from an artifact — a `.lean` byte, a
`.summary`, a `.lean.log`, or a `.gate.txt` — and where an artifact is missing, §7 says so
instead of guessing (round-29's own lesson, applied to round-29).

---

## 0. Reading guide

### 0.1 Scope tags (inherited from delta 1 §0.1, unchanged)

`[K]` kernel theorem · `[K0]` kernel, axiom-free · `[KD]` kernel whose content is a finite
`decide` · `[O]` open `def … : Prop` · `[E]` external computation, outside the kernel ·
`[?]` self-reported verdict with no tool mark · `[N]` **no artifact** (new in delta 2).

**`def : Prop` is never counted as a theorem**, and — round-29's correction — a `def : Prop`
count must be taken with `^\s*(noncomputable )?def +\w+.*: *Prop`, because the nullary-only
pattern misses every parameterised predicate this campaign writes (§3b). Where a module prints a
`def : Prop`, the print count below is stated as `theorems + def:Prop rows` and never merged.

### 0.2 Citation key — the six round-29 modules

| key | path | md5 (8) | lines | thm | prints | `def:Prop` |
| :--- | :--- | :--- | ---: | ---: | :-: | :--- |
| `[S100]` | `scratch-codex/persist-b/S100FinalHeadingCountDetermined.lean` | `4cf0c127` | 288 | 19 | 19 | 0 |
| `[S101]` | `scratch-codex/persist-b/S101SurvivorCountStratification.lean` | `cf9de8db` | 816 | 72 | 72 | 0 |
| `[S102]` | `scratch-codex/persist-b/S102BotOccupiedArcWordDecision.lean` | `e82d1d12` | 294 | 12 | 12 | **1** (`:150`, unprinted) |
| `[BP143]` | `scratch-codex/persist-bprime/BP143NonMonotonePortQuantity.lean` | `8b0d5cd1` | 335 | 16 | 16 | 0 |
| `[A296]` | `scratch-codex/persist-a-width/A296CutFreeSurvivorType.lean` | `356e00e7` | 271 | 17 | 17 + 1 | 1 (`:247`, printed) |
| `[CI93]` | `scratch-codex/persist-d/CaseI93SecondFamilyWitness.lean` | `a0959dd6` | 169 | 9 | 9 | 0 |

Counts are mine: `grep -cE '^(private |protected )?(theorem|lemma) '` against
`grep -cE '^#print axioms'`, then `grep -nE '^\s*(noncomputable )?def +\w+.*: *Prop'`. Private
declarations: **0** in all six. Every one of the six is `MD5_STABLE=yes` inside its own
`.summary`.

**Modules re-graded by round 29 (not round-29 deliverables).** `[S93]` `99b2c171` 2,235 lines;
`[S96]` `8314909d` 198; `[S97]` `8c376cb8` 402; `[S98]` `7e96c129` 353; `[S99]` `c34a2736` 232;
`[A295]` `021b511a` 339; `[R138]` `c2230479` 451; `[CI92]` `d292fdd7` 166. All eight md5s equal
delta 1's §8 table, i.e. round 29 re-graded the round-28 bytes and did not move them.

**One module that is not round 29 and must not be counted as one:** `CaseI94ThirdFamilyWitness`
(`a8d864d9`, 170 lines, 2026-12-10 08:4x) is on disk declaring `case94_W_b2_A_{ht,hk,h1,h2,h3,
hleg}`, `…_concl`, `…_inhabited` (`:117`) and `…_class_witness` (`:146`) at `(5, 79, false)`.
It has **no `.summary`, no `.lean.log`, no archive entry** at this snapshot — round 30 has no
gate directory. It is a file, not a result (§7 U4).

### 0.3 Gate-record key — and the two summaries that still carry no `GATE_TOOL=`

`research/gate-logs-2026-12-10-round29/` holds **7** `.summary` files, **5** `.lean.log`
files, `A296CutFreeSurvivorType.gate.txt`, `F9_CENSUS_LEAD_RUN.txt`, `GATE_TOOL_LEAD_RUN.txt`
and `INDEX.LANE-F8.tsv`. `grep -n GATE_TOOL *.summary` returns **five** lines:

| summary | `GATE_TOOL=` | what it means |
| :--- | :--- | :--- |
| `S100FinalHeadingCountDetermined.summary` | `manual-by-lead` | hand gate, modelled on the tool |
| `S101SurvivorCountStratification.summary` | `manual-by-lead` | hand gate |
| `S102BotOccupiedArcWordDecision.summary` | `manual-by-lead` | hand gate |
| `F9_CENSUS.summary` | `manual-by-lead` | hand gate (re-run twice by the Lead) |
| `A296CutFreeSurvivorType.summary` | `gate_round29.py` | **tool gate**, output in `.gate.txt` |
| `BP143NonMonotonePortQuantity.summary` | **absent** | `[?]`-shaped |
| `CaseI93SecondFamilyWitness.summary` | **absent** | `[?]`-shaped |

The round-29 Lead wrote that "the round-29 archive's `S102` and `BP143`/`CaseI93` summaries now
do" carry the marker. The bytes say **five of seven**, and the two exceptions are exactly the
two the sentence names. This is §6 L5. Their content is nevertheless the best-corroborated in
the archive — both were re-run by the Lead and their axiom rows are diff-identical to the lane
logs — so `[?]` here means "no author fingerprint", not "content missing". That is the
distinction delta 1 §0.3 built; round 29 half-applied it.

### 0.4 The round-29 archive has no `.lean.log` for `[A296]`

`ls research/gate-logs-2026-12-10-round29/*.lean.log` returns five files — `S100`, `S101`,
`S102`, `BP143`, `CI93`. `[A296]`'s tool gate archived `A296CutFreeSurvivorType.gate.txt`
instead, and **that file contains no `#print axioms` row**: it is the tool's per-module verdict
line plus its `INDEX` row. Consequently the claim "every `[A296]` declaration is `[propext]` or
`[propext, Quot.sound]`; no `choice`" appears in the Lead's prose and in the `.summary`'s
`BRIDGE=/MEASURED=` paragraphs but is **not recoverable from any archived artifact**. §7 U3.

### 0.5 Tools and reports cited

| key | path | md5 (8) | lines | bytes |
| :--- | :--- | :--- | ---: | ---: |
| `[GATE29]` | `scripts/gate_round29.py` | `05ddac19` | 1,860 | 77,247 |
| `[GATE29DOC]` | `research/GATE_TOOL_ROUND29.md` | `e03da50a` | 235 | 12,714 |
| `[F9C29]` | `scripts/fam17_witness_census_round29.py` | `d4bdce93` | **1,483** (recorded 1,470) | 70,172 |
| `[F9-29]` | `research/F9_ROUND29.md` | `f954e906` | 250 | 17,670 |
| `[DELTA1]` | `research/PREPRINT_V11_DELTA_V1.md` | `9df17258` | 679 | 49,732 |
| `[STATE]` | `research/CAMPAIGN_STATE.md` | `6eef1e41` → `a30074f4` | 5,876 → 5,896 | 888,074 → 892,446 |
| `[F8-28]` | `research/F8_ROUND28.md` | `cec0e0d5` | 400 | 31,099 |
| `[CAPBFS]` | `research/FAM17_CAP_BFS.md` | `bad45bba` | 393 | 19,035 |
| `[DAYTONA]` | `research/daytona-2026-12-08/SUMMARY.md` | `1eceb379` | 487 | 35,440 |

`[F9C29]` is the only line/byte disagreement in this table and it is a real one: its recorded
md5 `d4bdce93` matches today's bytes, and today's bytes are **1,483** lines. Both
`F9_CENSUS.summary` and `[STATE]` (`:221` at digest `6eef1e41`) say 1,470 for that same md5. A
line count that cannot be re-derived from the digest it is attached to is a citation hazard, not
a rounding error (§6 L6).

**`[STATE]` is a moving target and every §6 citation below is digest-qualified for that reason.**
It read `6eef1e41` / 5,876 lines at 08:51 and `a30074f4` / 5,896 lines at 08:54: the round-30
Lead is appending to it **while this delta is being written**, and the `:221` that carried the
1,470 sentence became `:241` in 20 lines of new heartbeat. A line number in a live file is not a
citation; a `(md5, line)` pair is. This is the same failure delta 1 §0.3 coded as `[?]`.

---

## 1. The round-29 delta: ten lanes, ten `LICENSES` / `DOES-NOT-LICENSE` pairs

Rows L1–L10 are the ten dispatched lanes. `ratio` is theorems-printed/theorems-declared; a
`def : Prop` row is shown separately and never added to it.

| # | lane | keys | ratio | tier | **LICENSES** (what you may write) | **DOES-NOT-LICENSE** (what you may not) |
| :-: | :--- | :--- | :--- | :--- | :--- | :--- |
| L1 | P1 final heading count-determined `[S100]` | `4cf0c127`/288/19 | 19/19 | `[K]`+`[K0]`×8 | "`turn` is a ±90° rotation independent of the incoming direction, so turns commute (`s100_turn_comm`, `:117`, `[]`), and the final heading after `P` phases is `(.right)^[P+2c]·north` with `c = #true` (`s100_wordTrace_snd_eq_dirOf`, `:144`, `[propext, Quot.sound]`), by induction, not by `decide`; the heading conjunct of `candidateGeom`/`prunePrefix` splits off **by `rfl`** (`:189`, `:194`, both `[]`)." | "the `2^24` enumeration is now cheap/irreducible/complete"; "popcount parity is a proved necessary condition on consistent words" — that composition is **not** in the file (§2.1, §7 U7). |
| L2 | P2 survivor popcount stratification `[S101]` | `cf9de8db`/816/72 | 72/72 | `[KD]`+`[K]` | "over `[S93]`'s **materialised** 61-chunk, 1,444-mask list, the popcount histogram is the kernel theorem `s101_stratum_total` (`:563`) = `[0,0,0,0,25,0,116,0,341,0,531,0,307,0,106,0,14,0,4,0,…]`, so all **1,444 / 1,444** survivors have **even** popcount with 0 odd; popcount separates but does not identify (`s101_stratification_refuted`, `:697`, `0x2842` vs `0xf`)." | "the survivor set is **characterised** by popcount" (refuted in the same file); "`survivorComplete 24 12` is discharged"; "every consistent word has even popcount" — the histogram is a count over a list, not a `∀` over words (§2.2). |
| L3 | P3 `BotOccupied` arc-word decision `[S102]` | `e82d1d12`/294/12 | 12/12 (+1 `def:Prop` unprinted) | `[K]`+`[O]` | "the bottom-layer **phase count** is computable from the bit word plus arc multiplicities (`s102_botPhaseCount`, `:145`), all `def`s free of `wordPos`/`wordTrace`/`upDepartures`, and `s102_decides_iff_botOccupied` (`:247`) bridges to the simulation under `ConsistentWord`, `0 < m`, `wordDrift = diagDrift m`." | "`BotOccupied` is now word-level / decided"; "positions **and** headings are eliminated" — headings are still the trajectory recursion (§2.3). |
| L4 | P4 non-monotone port quantity `[BP143]` | `8b0d5cd1`/335/16 | 16/16 | `[K]`+`[K0]`×4 | "the round-27 retirement rule is a **theorem for an arbitrary** `f` (`bp143_mono_count_no_strict_descent`, `:114`), its admissible class is **inhabited** (`bp143_Q_not_monotone` `:169`, `bp143_Q_has_strict_descent` `:178`), and `−N ≤ Q ≤ N` is proved and **attained** on both sides (`:188`, `:200`, `:212`, `:218`, the last two `[]`)." | "a new invariant was found": `Q = totalRight − totalLeft` **is** the net turn angle, the same quantity as L1's count-determined heading; "the `N − 2·#black` identity is proved" — it is a docstring (§2.4, §6 L4); "any `o(N)` port bound". |
| L5 | P5 cut-free survivor type `[A296]` | `356e00e7`/271/17 | 17/17 (+1 printed `def:Prop`) | `[K]`+`[KD]`+`[O]` | "a finite type of all length-`L` words now exists with `(a296_allWords L).length = 2^L` (`a296_card_words`, `:57`) and completeness (`:67`), so a `C^L` counting statement is **statable** from these bytes (`:247`); at `(n,L) = (5,10)` exactly **688 of 1,024** words are cut-free, assembled as `4 × 172` over four 256-word chunks (`:180`–`:190`, `:194`)." | "the density is `43/64` at every even `L ≥ 6`" — only `L = 10` is a theorem; `L = 6 → 43` and `L = 8 → 172` have **no** theorem, and the `172`s are per-chunk counts **at `L = 10`** (§2.5, §6 L3); "`C < 2` is false" (the true sentence is `C ≥ 688^(1/10) = 1.9221` at `L = 10` for this transport); "Front A's corridor is closed" — it is **relocated**. |
| L6 | P6 corridor cell `N = 9` `Round139…` | **none** | — | `[N]` | **Nothing about the corridor.** The only true sentence is procedural: "round-29 lane P6 had no deliverable at `2026-12-10 08:51`; `find` for `*R139*`/`*Round139*` returns nothing, and a `lean -M1536` on `/tmp/Round139RankOneRungNine.lean` is a running process, not evidence." | everything: no `9 ≤ N` sharpness, no third route, no exclusion of `N = 9`, no claim that the cell is or is not inhabited. A lane in flight is not a lane (§2.6, §7 U5). |
| L7 | P7 second `t = 5` class `[CI93]` | `a0959dd6`/169/9 | 9/9 | `[K0]`×7 + `[K]`×2 | "family 17's `N/b3/B` class has a **kernel inhabitant** at `(t,L,c) = (5,123,true)` (`case93_N_b3_B_inhabited`, `:118`, **`[]`**), with the six hypothesis atoms reproduced verbatim from `case91_N_b3_B` and nothing weakened; kernel-inhabited classes go **1 → 2 of 72**." | "family 17 is witnessed" (2 of 72); "the class is closed" (it was already proved by `case91_N_b3_B`; what is new is that its hypotheses are inhabited); "3 of 72" — `[CI94]` is on disk but ungated (§0.2, §7 U4). |
| L8 | F8 gate tool `[GATE29]` | `05ddac19`/1,860 | `SELFTEST_PASS=51/51` | tooling | "three round-28 defect classes are now **verdicts**: `PRIVATE_DECLS` → `REJECTED_PRIVATE_DECL`, `STALE_SUMMARY` (md5 **and** line count vs the file, `--fix-move` = rename only), `SELFTEST_ENCODES_ARTIFACT`; and it re-graded two round-28 acceptances **downward** on its own (`[S97]`, `[S98]`)." | "a `PASS` means the theorem is the one the round wanted"; "`FAIL` means did not compile" — the batch line prints `GATE_VERDICT=FAIL` for a worst-module `PASS_PARTIAL` (§2.8, §6 L11). |
| L9 | F9 witness census `[F9C29]` | `d4bdce93`/1,483 | `199/199` | `[E]` | "for the two `t = 5` classes the **closed form and a brute-force scan agree as sets** (30 = 30 solutions each, `empty-at-t = [4]`), the single mechanism is `m86 4 = 0`, `THIRD_PATH = 72/72` re-derives the `phi86` advance from the `.lean` text, and `CHANGED = 0` against round-28's md5 records." | "an `INHABITED` row is a kernel `∃`"; "`cap86` is proved"; "the 72 classes are kernel-inhabited" (2 are, §4.5); "`pred90` is complete beyond `t = 14`". |
| L10 | F10 delta 1 `[DELTA1]` | `9df17258`/679 | — | paper | "round 28's ten lanes are absorbed with an explicit does-not-license column, eight prose corrections, a 10-row UNVERIFIED register and full digests; six of its eight corrections were confirmed by the Lead, including the one that **withdrew a standing rule's justification** (§3a)." | "delta 1 is a verification": it corrects prose, it never re-runs Lean; and its own `S99`-first claim (L2 there) had to be re-examined here (§6 L1). |

**The one thing the delta changes about the campaign's shape:** round 29 produced a kernel
theorem that **removes the heading conjunct of the pruner** from the search (`[S100]`, by `rfl`
plus an induction), an exact kernel count over `[S93]`'s survivor list with 1,444 / 1,444 even
popcounts and 0 odd (`[S101]`), a **finite word type where A295 said none existed** (`[A296]`,
`2^L`), and a **second** kernel inhabitant of a family-17 class (`[CI92]` → `[CI93]`, both
archived with axiom rows) — while closing **no** front, deciding **no** `def : Prop` obligation,
and leaving the `2^24` enumeration exponential. No sentence here says "first": four of these
have predecessors in this campaign and the two that might not (`[S100]`'s `rfl` split,
`[A296]`'s `2^L`) are described by what they say, not by where they rank.

---

## 2. Per-lane detail

### 2.1 `[S100]` — the heading conjunct leaves the search; the enumeration does not

**Established, and the shape of the proof matters.** `s100_turn_comm` (`:117`) is
`cases b <;> cases b' <;> cases d <;> rfl` — nine cases, `[]` axioms. `s100_wordTrace_snd_eq_
dirOf` (`:144`) is a genuine `induction P` with the black case going through
`s100_right3_eq_left` (`:111`, `cases d <;> rfl`): white = one right turn, black = three, so
after `P` phases the heading is `s100_dirOf (P + 2 * s100_countTrue w P)`; its row is
`[propext, Quot.sound]`. `s100_candidateGeom_eq_heading_and_rest` (`:189`) and
`s100_prunePrefix_eq_heading_and_rest` (`:194`) close by **`rfl`** — so `S87.candidateGeom` *is*
`decide (heading = north) && decide (drift ≠ 0)`, definitionally, and the campaign's belief about
the pruner is now a kernel fact rather than a description. `s100_prunePrefix_congr_positional`
(`:218`) records that drift/phase stay positional.

**Ratio and axioms.** 288 lines, 19 theorems, **19/19** printed, 0 private, 0 `def:Prop`,
`EXIT=0` in 6.5 s at peak RSS 1,239 MB of 1,536. **8 rows axiom-free**; the two `P = 104`
evaluations (`:226`, `:230`) carry `Classical.choice` **inherited** from
`TwoCellDiagonal.stdHighwaySE` and disclosed in the header; the `P = 24` rows (`:234`, `:238`)
carry only `[propext]`.

**Scope.** Imports are `S96` and `TwoCellDiagonalExtremal` **only** — no `S93`, no `S101` — so
its agreement with L2 is a cross-check, not a shared dependency. The file states its own
ceiling: a constant factor removed, the exponential kept.

### 2.2 `[S101]` — a kernel histogram over a materialised list, and what that is worth

**Established.** `s101_hist` (`:165`) is a length-25 binning of a `List Nat`;
`s101_hist_append` (`:179`) is the binwise build-up; `s101_stratum_total` (`:563`) assembles
`S93.survivors24` from **61 chunk definitions** (60 nested `rw [s101_hist_append]`, one per join)
into the exact list
`[0,0,0,0,25,0,116,0,341,0,531,0,307,0,106,0,14,0,4,0,0,0,0,0,0]`. I recomputed that histogram
independently, from the 1,444 hex literals in `[S93]`'s 61 `survivors24_c*` defs, and got the
same 25 entries, `sum = 1444`, `distinct = 1444`, nonempty strata `{4,6,8,10,12,14,16,18}`, min
*mask* `0x2842` (popcount 4), max *mask* `0xffc108` (popcount 12). `s101_stratification_refuted`
(`:697`) is a real `∃`: `0x2842` and `0xf` share popcount 4 and differ under `prunePrefix 24 12`.
`s101_nonempty_strata_count` (`:734`) = 8.

**The parity law, stated exactly.** All odd bins are 0, so **1,444 of 1,444 survivors have even
popcount**. This is kernel-backed *as a count over the list*. What does **not** exist in the file
is the standalone `∀`-statement `prunePrefix 24 12 w = true → popcount w` even, and no theorem
consumes the parity at all. §7 U7.

**Ratio and axioms.** 816 lines, 72 theorems, **72/72** printed, 0 private, 0 `def:Prop`,
`EXIT=0` in 26.6 s, peak RSS 1,058 MB (lane reported 1,054). Axioms: the 61 stratum rows are
`[propext]` or `[propext, Quot.sound]`; `s101_popCount_pow2_sub_one` is the **single** row
carrying `Classical.choice`. `[S93]`'s own chunk docstrings say "chunk *i* of **60**" while 61
defs exist (`c0`…`c60`) — cite 61.

### 2.3 `[S102]` — positions out, headings still in, and one mis-reported `def : Prop`

**Established.** `s102_dir` is the bit recursion (equal to `inDir`, `:161`), `s102_outDir =
turn (w i) (s102_dir w i)`, `s102_layerAt` a ±1 running sum of `layerDelta (s102_outDir w i)`,
`s102_arcMult P w = (List.range P).map (s102_layerArc w)`, and `s102_botPhaseCount` a
`filter`-length over that record (`:145`). The only place the simulation enters is the proof
layer: `s102_layerAt_eq_layer_wordPos` (`:172`) is an induction with `wordPos` on the right, and
`s102_botLayer_eq_botLayer` / `s102_botPhaseCount_eq_layerPhases_length` transfer the record to
`botLayer`/`S43.layerPhases`. `filter_map_length` (`:195`) is the one piece of generic list
algebra. The bridge `s102_decides_iff_botOccupied` (`:247`) is **conditional** on
`ConsistentWord`, `0 < m` and `wordDrift P w = diagDrift m` — all three disclosed.

**The defect, and it is the round's most useful one.** `def s102_decides (m P : Nat)
(w : Nat → Bool) : Prop` at `:150` is a **parameterised** predicate and is **unprinted**; the
lane reported `0 def : Prop` and the file has 1. Under the corrected pattern (§3b) the tool
prints `defs_prop=0/1 → PASS_PARTIAL`, and the same pattern finds `[S98]`'s `BotFluxOccupied`
(`:101`), which nobody had counted either.

**Ratio and axioms.** 294 lines, 12 theorems, **12/12**, 0 private. **4 rows axiom-free**
(`s102_dir_eq_inDir`, `s102_outDir_eq_outDir`, `s102_arcMult_eq_map`,
`s102_botPhaseCount_eq_filter_length`); `filter_map_length` is `[propext]`; the other four carry
`Classical.choice` **inherited from `S43`** and disclosed.

### 2.4 `[BP143]` — the retirement becomes a theorem; the quantity is not new

**Established.** `bp143_mono_count_no_strict_descent` (`:114`) is the retirement rule **for an
arbitrary** `f : (Nat → Bool) → Nat → Nat`: monotone ⇒ no strict descent. `bp143_pvUpTo_mono`
(`:124`) and `bp143_pvUpTo_no_strict_descent` (`:130`) recover the round-27 statement about the
retired quantity. `def bp143_Q` (`:140`) is the sum of the four `turnVoltageUpTo` components;
`bp143_Q_eq_totalRight_sub_totalLeft` (`:149`, by `unfold` + `omega`) is the kernel-backed
identity; `bp143_Q_not_monotone` (`:169`) refutes monotonicity on the explicit word
`bp143_witness_word i = decide (i = 1)` (`:157`, transcript `:162`, `[]`); the bounds
`bp143_Q_le_N` (`:188`) / `bp143_Q_ge_negN` (`:200`) hold on both sides and are **attained**
(`:212` all-white `= 4`, `:218` all-black `= −4`, both `[]`); `bp143_separation` (`:275`) shows
`pvUpTo` saturating identically while `Q` reads `±4`.

**Ratio and axioms.** 335 lines, 16 theorems, **16/16**, 0 private, 0 `def:Prop`, `EXIT=0` in
23 s. **No row carries `Classical.choice`.** Four rows are axiom-free (`bp143_witness_vals`,
`bp143_Q_upper_tight`, `bp143_Q_lower_tight`, `bp143_separation`); the rest are
`[propext, Quot.sound]`.

**Scope, and it is the whole point of the pair.** `Q` **is** the net turn angle
`(totalRight − totalLeft)·90°`, i.e. the same invariant that L1 proves count-determined from the
other end. The admissible class is inhabited, but by a quantity every lane already uses; no
`o(N)` bound, no `tailVoltageSlack`/midpoint/highway consequence follows, and Front B′ stays
retired. The `Q = N − 2·#black` characterisation lives in a **docstring** (`:146`) with no
theorem behind it.

### 2.5 `[A296]` — A295's missing type exists; the density claim is one point wide

**Established.** `abbrev a296_Word L := Vector Bool L`; `def a296_allWords` (`:50`) is the
lexicographic enumeration; `a296_card_words` (`:57`) proves `(a296_allWords L).length = 2^L` by
induction; `a296_allWords_complete` (`:67`) proves every word occurs; `a296_allWords_nodup`
(`:93`) gives distinctness; `def a296_cutFreeList` (`:154`) and
`a296_cutFreeList_length_eq_countP` (`:168`) are the `Finset`-free subset. The bridge
`a296_cutFreeBelowDec_iff` (`:134`) is a **derivation** — `List.all_eq_true`,
`decide_eq_false_iff_not`, `of_decide_eq_false` — against `A295.CutFreeBelow` and
`A243.prefBlock`/`MatchAt`, not a rename.

**The measurement.** `a296_card_cutFree_5_10` (`:194`) proves `(a296_cutFreeList 5 10).length =
688` by splitting `a296_allWords 10` twice into four chunks of `a296_allWords 8` (256 words
each) and `simp only`-rewriting with the four `172` chunk theorems (`:180`–`:190`, each
`decide` under `maxRecDepth 5000`). So 688 = 4 × 172 is kernel-backed end to end.

**Scope.** Only `(n,L) = (5,10)` is a theorem. `43` and the `L = 8` total appear **nowhere** as
theorems; the file's own `-- UNPROVED OBLIGATION` block (`:239`–`:246`) states the general law as
`def a296_cutFreeCountingObligation` (`:247`, printed). The honest derived number: at `L = 10`
any `C^L` bound needs `C ≥ 688^(1/10) = 1.9221`.

**Ratio and axioms.** 271 lines, 17 theorems, **17/17**, 0 private, 1 printed `def:Prop`,
`EXIT=0` in 19 s under `[GATE29]`. The axiom profile claimed in prose (`[propext]` /
`[propext, Quot.sound]`, no `choice`) has **no archived row** (§0.4, §7 U3).

### 2.6 P6 — the lane that produced nothing, and why that is a datum

`[STATE]`'s round-30 entry records a live `lean -M1536` on
`/tmp/Round139RankOneRungNine.lean` (PID 3059795, 1.8 GB RSS) after 52 minutes, and that
`find . -name '*R139*'` and `find . -name 'Round139*'` both return nothing. I re-ran those two
`find`s at this snapshot: **still nothing** — `scratch-codex/persist-c/` holds no `Round139*`
file, and no round-29 `.summary` names it. There is therefore **no** artifact to gate, no ratio,
and no front-C claim from round 29's P6.

The right register entry is procedural, and it is the round-26 lesson restated: **a dispatch row
is not a result, and neither is a running process.** Compiling is not evidence; a `lean` in the
process table is not a theorem. If it lands, it lands as a round-30 (or round-31) module with
its own summary, and the `N = 9` cell remains open until then.

**Tier: `[N]`.** Ratio: none. Axioms: none. P6 is the only **round-29** lane whose honest §2
paragraph is "there is no file" — and the reason that is worth a paragraph at all is that a
reader of the dispatch table alone would have counted ten gated lanes.

### 2.7 `[CI93]` — 2 of 72, on the class that has no `t = 4` inhabitant

**Established.** Six hypothesis atoms at `(5, 123, true)` — `case93_N_b3_B_ht` (`:75`),
`_hk` (`:78`), `_h1` (`:81`), `_h2` (`:85`), `_h3` (`:89`), `_hleg` (`:93`) — each a `decide` on
closed numerals, each **`[]`**; `case93_N_b3_B_inhabited` (`:118`) is
`∃ t L c, t = 5 ∧ L = 123 ∧ c = true ∧ <the whole six-clause bundle>`, **`[]`**;
`_concl` (`:104`) and `_class_witness` (`:145`) import `case91_N_b3_B`'s conclusion and carry
`[propext, Classical.choice, Quot.sound]` **inherited** and disclosed. The Lead diffed the six
atoms against `CaseI91SeventeenthFamilyClasses.lean`'s binder list and found nothing dropped and
nothing added — the one way this lane class can be fake.

**Why it is a gain and not bookkeeping.** `N/b3/B`'s clause forces `o = 4` at `t = 4` with the
wrong parity, so it has **no** `t = 4` inhabitant; giving its hypotheses an inhabitant is
information, whereas re-proving an easy `t = 4` class would not have been.

**Ratio and axioms.** 169 lines, 9 theorems, **9/9**, 0 private, 0 `def:Prop`, `EXIT=0` in 1 s.
**7 rows axiom-free, 2 inherited** — and the inherited `choice` enters only through a theorem
the campaign already accepted. Count: **1 → 2 of 72**.

### 2.8 `[GATE29]` — three defect classes become verdicts, and one label stays wrong

**Real and self-testing.** `SELFTEST_PASS=51/51 (positive=25 negative=26)`,
`AST_AUDIT_OK=yes` with `sanctioned=1 outside=0` (one `subprocess.run` at `:1118` in
`gate_one`), `SELFTEST_ENCODES_ARTIFACT=0` — all four re-read from `GATE_TOOL_LEAD_RUN.txt`,
which is the Lead's own run and is archived (md5 `6d8bf7ba`, 45 lines). Class P counts
`private theorem|lemma` from the blanked source view and makes `PASS`/`PASS_PARTIAL` unreachable
at `n > 0`; class S compares a summary's recorded md5 **and** line count to the file and renames
(`--fix-move`) rather than deletes; class T parses a self-test for 32-hex literals, md5 string
comparisons and byte/line counts ≥ 100.

**What it did on its real-module run** (7 modules, `GATE_TOOL_LEAD_RUN.txt`): `[S96]`
`printed=7/7 defs_prop=0/2 → PASS_PARTIAL`; `[S97]` `11/12 defs_prop=1/1 PRIVATE_DECLS=1 →
REJECTED_PRIVATE_DECL`; `[S98]` `11/15 defs_prop=0/1 PRIVATE_DECLS=4 →
REJECTED_PRIVATE_DECL`; `[S99]` `16/16 → PASS`; `[A295]` `27/27 defs_prop=0/1 →
PASS_PARTIAL`; `[R138]` `15/15 defs_prop=0/2 → PASS_PARTIAL`; `[CI92]` `9/9 → PASS`.

**The one wart, quoted rather than fixed:** the batch line is
`GATE_VERDICT=FAIL  (modules=7, all_PASS=False, selftest_pass=True, ast_audit=True)` while the
worst per-module verdict is `PASS_PARTIAL` and every module has `errors=0`. Five partials plus
two passes is not a `FAIL`; the four-name aggregate is a round-30 obligation (§6 L11).

### 2.9 `[F9C29]` — a census that re-derives its own inputs, and the tier it stays on

**Established (TIER: EVIDENCE, stdlib only).** For `N/b3/B#18` `(5,123,true)` and
`W/b2/A_m-1#16` `(5,79,false)`: an **O(1) closed form** (interval + parity) and a **brute-force
scan** over `L ∈ [0, cap86 t]` agree on all 11 `t ∈ [4,14]` **as sets**, 30 = 30 solutions each,
`empty-at-t = [4]`; the single mechanism is `m86 4 = 0` making the window counts
`(m86 t + 1)//2` and `m86 t//2` vanish at `t = 4` and only there (checked to `t = 200`).
`THIRD_PATH = 72/72` parses `phi86, k86, o86, X86, c86, m86, cap86, turn, lamPQ, u34, succPQ`
**out of the `.lean` source** and interprets them, with six source-mutation controls that
**do** fail (19/72 and 18/72 induced). `CAUGHT = 284/284` negated clause atoms.
`INHABITED = 72/72`, `CLAUSE_MATCH = 72/72`. Provenance: 8 input files, `CHANGED = 0`; the
`def pred90` block md5 `83b231d5` identical to round 28's record. Read-only proved from its own
AST: 2 `open()` sites, both read mode (`:151` `rb`, `:663` `r`), 0 non-read modes, 0 spawn/net.
Two consecutive runs byte-identical (312 lines).

**Tier and ceiling.** `cap86` is BFS-derived, not proved; an `INHABITED` row is **never** a
kernel `∃`; `pred90` completeness past `t = 14` is open; 70 of 72 classes rest on evidence.
Report carries 14 `TIER: EVIDENCE` markers over 174 marked evidence rows.

### 2.10 `[DELTA1]` — the paper, and the one rule it invalidated

**Established.** `[DELTA1]` (679 lines, `9df17258`) carries round 28 in the skeleton this file
reuses: scope tags, a citation key with md5/lines/thm/prints/`def:Prop`, a license /
does-not-license pair per lane, a `private`-ban methods section with a **transcribed
experiment**, a route ledger, a Daytona section, eight `LEAD-PROSE-CORRECTIONS` (L1–L8) and a
ten-row UNVERIFIED register. The Lead checked all eight against the bytes and confirmed six,
including **L7**, which withdrew the round-28 justification for the `private` ban while keeping
the rule (§3a).

**What it could not carry, and why this file exists.** It was written at 07:58, before `[A296]`
(08:35) and before the tool's re-grade of `[S96]`/`[S97]`/`[S98]`/`[A295]`/`[R138]`. Its §2
therefore reads round-28 verdicts as filed, and round 29 changed five of them. Its own
`L2` (S99 not first) is re-examined in §6 L1 below and **holds**, with a sharper witness list.

**Tier: paper.** No ratio. Its claims are about other files' bytes, which is exactly the tier
that needs an UNVERIFIED register.

---

## 3. Methods: four rules round 29 added or corrected

### 3(a) The `private theorem` ban — the right reason, and the retracted one

**Round 28's stated reason is withdrawn.** It recorded that a private declaration is
unaddressable by `#print axioms`, citing the mangled name `_private.<mod>.<n>.<name>` and the
guillemet form. `[DELTA1]` §3 transcribed an experiment against that claim — three files in
`/tmp/privtest`, `lean 4.36.0` — and the row that matters is:

```
#print axioms hidden          -- '_private._stdin.0.hidden' does not depend on any axioms
#print axioms «hidden»        -- same row, mangled name shown
```

Both **work inside the declaring module**. What fails is the mangled form *as a name*, and
**every** form from another module (`#print axioms PrivTest.secret` → `unknownIdentifier`).

**The rule survives; the slogan does not.** A private helper the file never prints is
permanently unauditable by a **downstream** reader — a coverage number that counts only public
declarations is the number that misled this campaign (`[S97]`'s `en_gate_black`, `[S98]`'s four,
and `[S92]` — which I re-counted for this file: 16 `theorem`/`lemma`, 12 `#print axioms`, **5**
`private`, i.e. `b9050fb9`, 401 lines). So the ban stays, on the ground "cross-module unauditability",
and the sentence "private declarations cannot be seen by `#print axioms`" must not be written
again. `[GATE29]`'s class-P reason line still carries the **old** wording verbatim
(`reason: PRIVATE_DECLS=1: private theorem/lemma cannot be addressed by #print axioms`), which
is a round-30 fix, not a defence.

**Corollary for gate readers.** `PASS` on a module with `PRIVATE_DECLS=0` says the *declaration
count* is auditable; it says nothing about whether the printed theorem is the one the round
wanted (`[GATE29DOC]` §6 says so first).

### 3(b) Counting `def : Prop` — the pattern must match a **parameterised** def

**The defect.** Round 28's regex `def [Name] *: *Prop` matches only nullary predicates. Round 29
found two misses that had been carried as zeros:

| module | declaration | what a nullary-only count said | truth |
| :--- | :--- | :--- | :--- |
| `[S102]`:150 | `def s102_decides (m P : Nat) (w : Nat → Bool) : Prop` | 0 | **1** |
| `[S98]`:101 | `def BotFluxOccupied (m P : Nat) (w : Nat → Bool) : Prop` | 0 | **1** |

The lane's own report said `0 def : Prop`; the Lead's hand gate said 0; the file says 1. The
tool, once handed the corrected axis, printed `defs_prop=0/1 UNPRINTED=1 … s102_decides` and
reproduced the finding **without being told** — which is the property that makes a tool outrank
prose about itself.

**The rule, written out.** A `def : Prop` count must be taken with

```
^\s*(noncomputable )?def +\w+.*: *Prop
```

and the resulting declaration must be classified by **arity**: a parameterised predicate is
*vocabulary*, a nullary `def … : Prop` is an *open obligation*. `[GATE29]`'s
`defs_prop=0/2` on `[S96]` (two nullary obligations, `s96_survivorComplete_24`,
`s96_no_consistent_word_24`) and `defs_prop=0/2` on `[R138]` (`EvenSep`, `ThirdTraversal`, both
parameterised) print the **same shape** for two very different things — round 30's F8 brief
carries two fixed regression cases (`s102_decides`, `BotFluxOccupied`) to force the split.

**Consequence for reading round-28's grades.** `[S99]`'s unqualified `PASS` with
`defs_prop=0/0` is clean; `[A295]`'s `PASS_PARTIAL` is an unprinted *predicate*; `[S96]`'s
`PASS_PARTIAL` is two unprinted *obligations*. The tier differs even when the ratio does not.

### 3(c) `decide` chunk size is **measured per predicate**, not fixed at 24

**Round 28's rule was "≤ 24-word chunks".** It was sized for `[S93]`'s heavy predicate and had
been repeated as if universal. Round 29's P5 measured otherwise and said so: a single
**512**-word `decide` **OOMs at `-M1536`**, while **256** is safe; the lane therefore assembled
`[A296]`'s 688 as four 256-word `decide` theorems (`:180`–`:190`) rather than as the ~43
chunk theorems of 24 the old rule implied for the full 1,024-word space.

| module | predicate weight | chunk actually used | evidence |
| :--- | :--- | :--- | :--- |
| `[S93]` → `[S101]` | `prunePrefix 24 12` over 24-bit masks | **24** masks per chunk, 61 chunks | `[S93]`:78… `survivors24_c0` docstring "24 masks"; `[S101]`:563 has 60 joins |
| `[A296]` | `a296_cutFreeBelowDec 5` over 10-bit words | **256** words per chunk, 4 chunks + `rw` | `[A296]`:180–`:194`; 512 OOMs at `-M1536` |

**The rule.** *Measure the largest safe chunk for this predicate and state what it is.* A fixed
`24` is neither necessary (it wastes a cheap predicate's budget) nor sufficient (a heavier
predicate may need less). Two caveats: `[S93]`'s **24** is what the materialised file uses, and
no artifact records a measurement that 24 is *maximal* for that predicate (§7 U6); and a chunk
size is only reproducible if the memory bound is quoted with it (`-M1536` here, peak RSS 1,239 MB
for `[S100]` and 1,058 MB for `[S101]` at 24-mask chunks).

### 3(d) `GATE_TOOL=manual-by-lead` — a hand gate and a tool gate must be distinguishable

**The defect class.** Round 28's archive mixed two kinds of `.summary` with no marker: ones a
tool wrote (with a `--- static ---` block and an archived `.olean`) and ones a reviewer wrote.
`[DELTA1]` §0.3 counted three of fourteen as unattributable. A reader cannot tell a parsed
verdict from a transcribed one by looking.

**The rule.** Every Lead-written gate summary carries `GATE_TOOL=manual-by-lead`; every tool gate
carries the tool's name. Adopted in round 29 and applied to **five of seven** round-29 summaries
(§0.3): `S100`, `S101`, `S102`, `F9_CENSUS` = `manual-by-lead`; `A296` = `gate_round29.py`
(with `A296CutFreeSurvivorType.gate.txt` as the machine output).

**Why the marker is load-bearing and not cosmetic.** A tool gate and a hand gate differ in what
they can be wrong about. Hand gates in this campaign have three times counted the wrong thing
(`[S102]`'s `def:Prop`, `[S96]`'s two obligations, `[S97]`'s private theorem); tool gates have
never miscounted but cannot see a false theorem at all. `[GATE29DOC]` §6 states the tool's
boundary and the campaign adopted it verbatim: `PASS` means the kernel accepted *this file at
this md5 with these axiom rows, no forbidden source token, and a print row for every theorem and
every `def : Prop`* — **it cannot see a false theorem, a theorem that was never written, a stale
imported `.olean`, or an artifact constant hidden behind a variable.**

**Two residuals.** (i) `BP143` and `CI93` summaries still lack the marker (§6 L5). (ii) A
`GATE_TOOL=` line names the author of the record, not the identity of the gate; `A296`'s is
attributable only because its `.gate.txt` was archived alongside — which is why §0.4's missing
axiom rows matter.

---

## 4. The route ledger, updated

### 4.1 Front A — the counting corridor is **relocated**, not closed

Round 28 ended with A295's gap stated in the module's own words: a `C^L` bound was *unstatable*
because no finite type of length-`L` words existed. `[A296]` closes **that** gap —
`a296_card_words` (`:57`) gives `(a296_allWords L).length = 2^L` and `a296_allWords_complete`
(`:67`) gives exhaustiveness — so the bound is now writable, and `:247` writes it as an
obligation.

What the first measurement says, in the correct direction:

> at `(n, L) = (5, 10)`, **688 of 1,024** words are cut-free (`4 × 172` over four 256-word
> `decide` chunks). So any `C^L` bound for this transport needs `C ≥ 688^(1/10) = 1.9221`, and
> every `C < 1.9221` fails **at `L = 10`**.

The tempting inverse — "`C < 2` is therefore false" — is true in the wrong direction and must
not be proved as if it refuted something (`2^10 = 1024 ≥ 688` is the trivial inequality). The
honest ceiling: the `C < 2` law fails for the **naive four-identical-rows transport** at
`L = 10`; a richer word→block map is untouched and unrefuted. **Relocation, not progress toward
closure** — and strictly better than round 28's "not even statable".

### 4.2 Front B — one conjunct removed by theorem, one parity law measured

Two lanes, blind to each other, and the import graph proves it: `[S100]` imports `S96` +
`TwoCellDiagonalExtremal` **only**; `[S101]` imports `[S93]` directly.

* **`[S100]` [K].** The final heading after `P` phases is `(.right)^[P + 2c]·north` where
  `c = #true` (`:144`, by induction); `decide ((wordTrace w P).2 = .north)` is therefore the
  single weight-class test; and the split from `S87.candidateGeom` / `S87.prunePrefix` to
  `heading && rest` is **`rfl`** (`:189`, `:194`). The pruner's conjunct structure is a kernel
  fact, not a description.
* **`[S101]` [KD] over `[E]` data.** Over `[S93]`'s 1,444 materialised masks: **1,444 / 1,444
  even popcount, 0 odd**, as the 25-bin histogram theorem `:563` shows (odd bins all 0). With
  `P = 24`, north forces `2k − 24 ≡ 0 (mod 4)`, hence `k` even — exactly the measured law.

**What this does not do.** It does **not** close Front B and it does **not** make the parity a
`∀`-statement:

1. `s100_survivor_popcount_even` **does not exist**. The derivation (compose `:144` with the
   `rfl` split and `[S93]`'s survivor property) is named in `[S100]`'s own header and in
   `[STATE]`, and is a natural round-30 obligation — it is not a theorem at this digest (§7 U7).
2. `s93_no_consistent_word_24` / `Not (ConsistentWord 24 w)` / `s96_survivorComplete_24` stay
   **OPEN**; `[S101]` counts an already-materialised list and proves no completeness.
3. Drift and phase conjuncts stay positional (`s100_prunePrefix_congr_positional`, `:218`), so
   **the `2^24` enumeration remains exponential** — a constant factor removed (the odd-weight
   half pre-filtered at even `P`), not the exponential.
4. Parity is *necessary* at `P = 24` and is **not** sufficient: `0xf` and `0x2842` share popcount
   4 and differ under `prunePrefix 24 12` (`[S101]`:697).

### 4.3 Front B′ — the retirement is a theorem; the admissible quantity is the old invariant

`[BP143]`:114 makes "monotone ⇒ no strict descent" a theorem **for an arbitrary `f`**, so the
round-27 retirement rule is no longer a paragraph in the state file. Its admissible class —
word-level **and** non-monotone — is now **inhabited** (`:169`, `:178`), bounded and attained
(`:188`, `:200`, `:212`, `:218`), and separated from the retired quantity (`:275`).

But `bp143_Q = totalRight − totalLeft` **is the net turn angle**: `turn` is a ±90° rotation
independent of the current heading, so after `N` phases the heading has rotated by
`(totalRight − totalLeft)·90°`. That is the *same* invariant L1 proves count-determined. So:

> the admissible class is inhabited — **but not by new information**. Front B′ **stays retired**;
> the `±N` bound is the trivial `±1`-random-walk bound; no `o(N)` port bound, no
> `tailVoltageSlack`/midpoint/highway consequence follows.

What the lane legitimately buys is (a) the retirement as a theorem, (b) demonstrated
non-emptiness of its admissible class, (c) a bounded-and-attained quantity with axiom-free
tightness witnesses, and (d) a cross-lane convergence signal: an independent lane landed on the
quantity the Lead had derived by hand from turn commutativity.

### 4.4 Front C — the residue is a named gate, and round 29 added nothing to it

Round 29's P6 (`Round139RankOneRungNine`) has **no deliverable** (§2.6). The Front-C state at
this digest is therefore unchanged from round 28's: `[R138]` proves the `N = 8` cell eliminated
**twice** (`r138_rank_one_counterexample_obstruction_N_ge_nine`, and again via even separation),
the productive direction of even separation **is** `[R137]`'s open `r137_unicyclic_revisit_le_
one_open` — the sixth route proved equivalent to its own open problem — and the per-edge gate is
`undMult ≤ 2` failing iff `EvenSep ∧ ThirdTraversal`. The intended refutation does not exist:
`revisitCount = 1` coexists with even separation on `tbBoard` at `N = 9`.

The corridor's sharp boundary is `9 ≤ N`; the cell `N = 9` is **not** inhabited and **not**
excluded at this snapshot. `[R138]`'s `PASS_PARTIAL` is for two **parameterised** predicates,
i.e. vocabulary, not coverage (§3b).

### 4.5 Front D — family 17: 2 of 72 kernel-inhabited, 70 on evidence

`[CI92]` gave class `E/b1/r1` a kernel `∃` at `(4, 35, false)`; `[CI93]` gives class `N/b3/B` a
kernel `∃` at `(5, 123, true)`, §2.7. So:

> **family 17 is 72/72 printable and 2/72 kernel-inhabited**; the other 70 rest on the census's
> `[E]` rows, and `cap86` is BFS-derived, not proved. No assembly obligation (step closure,
> drift bound, `case91_step_open`) is touched by either.

`[CI93]`'s class is one of exactly two that are arithmetically empty at `t = 4`, which is why it
is information rather than bookkeeping. **`3 of 72` is not a sentence this delta licenses**:
`CaseI94ThirdFamilyWitness.lean` (`a8d864d9`, 170 lines) sits on disk declaring
`case94_W_b2_A_inhabited` for the *other* `t = 5` class `(5, 79, false)`, and it has no
`.summary`, no `.lean.log` and no archive entry — it is a file, not a gated result (§7 U4).

---

## 5. Daytona: the seventh consecutive zero-new-data round

Verified on the bytes at this snapshot, not quoted from prose.

* `find research/daytona-2026-12-08 -type f -printf '%TY-%Tm-%Td %TH:%TM %p' | sort -r | head`
  returns `SUMMARY.md` first at **2026-12-09 23:01**, then `DAYTONA_CROSSCHECK_ROUND23.md`
  at 22:56, `…ROUND22.md` 22:23, `…ROUND21.md` 21:07, `…ROUND20.md` 20:05. Nothing written in
  roughly **10 hours**.
* `[DAYTONA]` = `SUMMARY.md`, md5 `1eceb379`, 487 lines, 35,440 B — the same bytes delta 1
  measured.
* `sat_results.log` (3,017 B, `2026-12-08 23:44`): `result=s UNSATISFIABLE` **6**,
  `result=s UNKNOWN` **1**, `START` lines **21**, `DONE` lines **13** (so **8** jobs with no
  verdict), `find -iname '*.lrat' -o -iname '*.lpr'` → **0** files.

Grade **`\SAT`**, unchanged: six box-relative UNSAT verdicts with **no retained LRAT/LPR
certificate**, one `s UNKNOWN` at 85,619 s, eight jobs without a verdict.

Not citable for: "no highway of period `P` exists"; "`P = 104` has a verdict"; "the box is
alive". This is the **seventh consecutive round** since 12-08 in which the newest artifact has
not moved, and the sentence that follows is the one that matters:

> **A machine that has stopped producing is not a result.** Its last write is a boundary of the
> record, not evidence about the ant. Silent instrument, silent absence of data — and the sixth
> and seventh rounds say exactly the same thing as the first, which is why it is now one line
> here and not a section.

---

## 6. LEAD-PROSE-CORRECTIONS（散文纠错表）

Every row is a place where round-29 prose and the bytes disagree. The bytes win. `found`
names the first reader who caught it; rows marked **F10-2** were found while writing this file
and were not in any earlier record.

| # | 原句 (as written) | 错在哪 | 更正 | 谁发现的 |
| :-: | :--- | :--- | :--- | :--- |
| L1 | "`S99` is the campaign's first full `PASS`" (round 28) | not first, and not even as filed: of the **14** `GATE_VERDICT=` lines in `research/gate-logs-2026-12-10-round28/*.summary`, **8** are exactly `PASS` (PartialLabelled=false) and **7** of those precede `S99` — `A295`, `B149`, `CaseI91`, `CaseI91b`, `CI92`, `S95`, `S96` | **withdrawn.** `[S99]` is the sole **round-28-new** module at unqualified `PASS`. Under the round-29 axis the precedent set shrinks to five (`A295`, `S96` become `PASS_PARTIAL`), but the "first" claim is false either way | `[DELTA1]` L2, re-verified here by counting the archive |
| L2 | "`BP143` is the campaign's **second** full `PASS`" (round 29, P4 section) | inherits L1's error; as filed it would be the **ninth** such record, and under the corrected axis the seventh | **withdrawn.** The correct sentence is "`[BP143]` reaches full coverage (16/16, 0 private, 0 `def:Prop`, no `choice`) **as an additional** full pass" | round-29 Lead (self-retraction) + this file |
| L3 | "the cut-free density is `43/64 ≈ 0.672` at **every even `L ≥ 6`** (counts `43, 172, 688`), hence per-word growth rate exactly 2, and `C < 2` is **in fact false**" (`[A296]` header `:21`–`:22`; stronger in the lane report) | **only `L = 10` is a theorem.** No theorem states `43` for `L = 6` or `172` for `L = 8`; the four `172`s in the file are **per-chunk counts at `L = 10`** (`[A296]`:180–`:190`), not an `L = 8` total. The general law is the **unproved** `def` at `:247`, and the file's own header hedges ("almost certainly false", "UNPROVED OBLIGATION") | density is a **1-point measurement plus a pattern guess**. Proved: at `L = 10`, `688/1024`, so any `C^L` bound needs `C ≥ 688^(1/10) = 1.9221` | round-29 Lead (`[A296]` `LEAD_CORRECTION=`), confirmed here from the theorem list |
| L4 | "`bp143_Q w N = N − 2·(#black in [0,N))`" presented as the lane's identity (`[BP143]` report + header) | the kernel-backed identity is `bp143_Q = totalRight − totalLeft` (`:149`). The popcount/colour-imbalance form appears **only in the docstring at `:146`**; there is **no theorem** of that shape in the file | quote the popcount form as **prose, on the evidence tier**, never as proved. The kernel content is `[propext, Quot.sound]` on `:149` plus `totalRight ≤ N` | round-29 Lead ("Correction one"), verified here by listing all 16 theorem statements |
| L5 | "the round-29 archive's `S102` and `BP143`/`CaseI93` summaries **now do** carry `GATE_TOOL=manual-by-lead`" | `grep -n GATE_TOOL research/gate-logs-2026-12-10-round29/*.summary` returns **5** lines of **7** files: the marker is on `S100`, `S101`, `S102`, `F9_CENSUS`, `A296` — and **not** on `BP143` or `CI93`, the two the sentence names | five of seven. `[BP143]`/`[CI93]` are `[?]`-shaped (no author fingerprint) although their content is the best-corroborated in the archive; the two missing markers are a round-30 clerical fix | **F10-2** |
| L6 | "`scripts/fam17_witness_census_round29.py` (**1,470** lines, md5 `d4bdce93…`)" (`F9_CENSUS.summary`:1, and `[STATE]`:221 at digest `6eef1e41` → `:241` at `a30074f4`) | `wc -l` on those exact bytes = **1,483**; the md5 in the same sentence matches today's file, so a reader cannot detect the drift by digest | 1,483 lines, 70,172 B, md5 `d4bdce93…`. A line count must be re-derivable from the digest it is printed beside | **F10-2** |
| L7 | "`[A296]` … `THEOREMS=17 PRINT_ROWS=17`" (`.summary`), read by any downstream table as "17 print rows" | the file has **18** `#print axioms` directives: 17 theorems + the printed `def:Prop` at `:247`. `PRINT_ROWS` counts **theorems only**, so it under-counts by exactly the row the round-29 axis was introduced to make visible | 17/17 theorems **plus** 1/1 `def:Prop`; total 18 rows. `[A296]`'s tool line (`printed=17/17 defs_prop=1/1`) is the citable form | **F10-2** |
| L8 | "`[A296]`: every declaration is `[propext]` or `[propext, Quot.sound]`; no `choice`" (Lead prose + `.summary`) | the archive holds **no `[A296]` `.lean.log`**, and `A296CutFreeSurvivorType.gate.txt` contains **no `#print axioms` row** — only the verdict line and the `INDEX` row | the axiom profile is **unarchived**, not "verified". Re-run `gate_round29.py` on the bytes with a per-declaration row, or accept it as a claim without an artifact | **F10-2** |
| L9 | "the round-28 archive shows `B149`/`S95`/`A295`/`CaseI91`/`CaseI91b` already at unqualified `PASS`" (round-29 retraction of L1/L2) | the conclusion is right, the witness list mixes axes: `A295` and `S96` are `PASS` **as filed** but `PASS_PARTIAL` under the round-29 axis (`defs_prop=0/1`, `0/2`); `CI92` (also `PASS` as filed, and still `PASS` by the tool) is not named | five precedents survive the corrected axis (`B149`, `CaseI91`, `CaseI91b`, `CI92`, `S95`); the two-axis mixture is what makes the count unreproducible | **F10-2** |
| L10 | "min survivor `0x2842` (popcount 4), **max survivor** `0xe75f6f` (popcount 18)" (Lead, `[S101]` acceptance) | true of **popcount** (matching `[S101]`:716/:725), false of **value**: the largest mask in `[S93]`'s list is `0xffc108` (popcount 12), and `0xe75f6f < 0xffc108` | say "min-**popcount** survivor" / "max-**popcount** survivor", as the declarations are named; the max **value** is `0xffc108` | **F10-2** |
| L11 | `GATE_VERDICT=FAIL  (modules=7, all_PASS=False …)` as the batch line of `GATE_TOOL_LEAD_RUN.txt` | with `errors=0` on all seven, `SELFTEST_PASS=51/51` and `AST_AUDIT_OK=yes`, the word `FAIL` describes a **partial** batch; a reader takes it as "did not compile" | the four-name aggregate (`ALL_PASS`/`PARTIAL_PRESENT`/`REJECTED_PRESENT`/`FAIL`) is a round-30 F8 obligation; until then, cite **per-module** verdicts, never the batch line | round-29 Lead ("one wart"), byte confirmed here |

**Pattern, stated once so it is not relearned:** five of the eleven (§6 L1, L3, L4, L9, L11) are
**grade or axis errors on a true result** — the mathematics survived, the adjective did not. Four
(L5–L8) are **archival**: a marker, a line count, a column meaning, a missing log. Two (L2, L10)
are copies of an earlier error. None of them is a false theorem, which is the only kind of error
the gate tool would have caught.

---

## 7. UNVERIFIED 登记表

Nothing below is used as a premise above. Each row names the artifact that would settle it, and
who can produce it.

| # | 什么没验证 | 为什么没验证 | 谁能在什么条件下验证 |
| :-: | :--- | :--- | :--- |
| U1 | `cap86` really bounds family 17's class width | `[CI93]`:29-class prose and `[F9-29]` §7.1 both say BFS-derived; the bound is a **measured upward scan** on `t = 4..14`, not a theorem | a `def cap86` plus a kernel proof of the bound it is used as (needs `case91_step_open`-style drift/step lemma); the F9 lane, in a round where that obligation is dispatched |
| U2 | `[S93]` and `[S94]` still build at `99b2c171`/`b87bee3b` | round 29 re-graded **other** modules; the archive has no `.summary` for either, and I ran no Lean | two `.summary` files with `EXIT=0`, `md5_after` equal to those digests, 63 + 15 rows; the Lead, one gate run |
| U3 | `[A296]`'s per-declaration axiom sets | no `[A296]` `.lean.log` in the archive and `A296CutFreeSurvivorType.gate.txt` carries **no** `#print axioms` row (§0.4) | re-run `gate_round29.py --module scratch-codex/persist-a-width/A296CutFreeSurvivorType.lean --archive /tmp/…` and archive the log; the F8 owner |
| U4 | family 17 is 3/72 kernel-inhabited | `CaseI94ThirdFamilyWitness.lean` (`a8d864d9`, 170 lines) is on disk but has no `.summary`, no `.lean.log`, no archive entry, and round 30 has no gate directory | a `.summary` with `EXIT=0`, 9/9, `case94_W_b2_A_inhabited` **`[]`**, and the hypothesis atoms diffed against `case91_W_b2_A`; the round-30 P7 gate |
| U5 | round-29 P6 produced anything | no `Round139*` file exists; a `lean` process and a `/tmp` probe are not artifacts (§2.6) | an installed `persist-c/Round139RankOneRungNine.lean` with a `.summary`; nothing else counts |
| U6 | 24 masks is the **maximal** safe `decide` chunk for `[S93]`'s predicate | `[S93]`'s chunking is observed at 24 (`:78` "24 masks"); no artifact records a probe at 48/96/128, and §3c's rule is "measure, don't assume" | a `/tmp` probe sweep at fixed `-M1536` recording peak RSS per chunk size for `prunePrefix 24 12`; P2 or F8, any round |
| U7 | popcount parity is a **necessary condition on consistent words** | the `∀`-statement does not exist: `[S100]` gives the heading normal form and the `rfl` split, `[S101]` gives a histogram over a list, and **nobody composed them** | a printed theorem `P % 4 = 0 → candidateGeom P w = true → popcount w` even (`s100_survivor_popcount_even`), with an axiom row; round 30 lane P1 |
| U8 | `bp143_Q = N − 2·#black`, and that `Q` and popcount mutually determine each other | the popcount form is a docstring (`[BP143]`:146); no theorem states either direction of the mutual determination | one printed theorem per direction over `(w, N)`, plus a `#print axioms` row; round 30 lane P4 |
| U9 | `[S102]`'s three side conditions are the ones the bridge needs | I read `s102_decides_iff_botOccupied` (`:247`) and its disclosure, not a proof that each hypothesis is necessary; and the result is explicitly not a decision procedure for arbitrary consistent words | an `∃` pair refuting one hypothesis' removability, plus a statement in the file's own voice about arbitrary consistent words; P3 successor (round-30 lane P3 targets exactly this) |
| U10 | the 72 `INHABITED` census rows | `[F9-29]` §0 declares `TIER: EVIDENCE` and `cap86` BFS-derived; an inhabitant found this way is **never** a kernel `∃`; 2 of 72 have kernel witnesses | `[CI92]`-style `∃` modules for the remaining 70 (§4.5); a lane per class, or one parametrised module |
| U11 | the 199/199 census self-test and the 51/51 gate self-test | I ran **neither** script; I verified only the byte-level arithmetic (S93's 1,444 literals, the histogram, the 61 chunk defs) | `python3 scripts/fam17_witness_census_round29.py --selftest-only` and `python3 scripts/gate_round29.py --selftest`, both archived with output; anyone with a shell |
| U12 | whether the Daytona box is still provisioned | a directory tree cannot say, and its newest file is 10 h old (§5) | a fresh `SUMMARY.md` with a newer mtime, or a recorded `\SAT`-grade run; the Daytona operator |

**Explicitly not done, and therefore not claimed:** I compiled nothing, so **no** statement in
this file is a new kernel result; every `[K]` above is a citation of a row someone else's gate
printed.

---

## 8. Provenance appendix — full digests, so two same-named artifacts cannot be confused

Measured `2026-12-10 08:5x` with `md5sum`, `stat -c %s`, `wc -l`, `stat -c %y`.

### 8.1 Round-29 modules (the six lanes that produced a `.lean`)

| key | md5 (full) | bytes | lines | mtime |
| :--- | :--- | ---: | ---: | :--- |
| `[S100]` | `4cf0c1270fbe8dd0d05249976296bd69` | 13,077 | 288 | 2026-12-10 08:01 |
| `[S101]` | `cf9de8db3dee4d9c566e0e3bcb027a11` | 33,291 | 816 | 2026-12-10 07:57 |
| `[S102]` | `e82d1d1272e061ab022bb0f8ff22ea10` | 13,107 | 294 | 2026-12-10 07:57 |
| `[BP143]` | `8b0d5cd104f6a27571ca6ace470e06ff` | 16,364 | 335 | 2026-12-10 07:57 |
| `[A296]` | `356e00e71652c7ccdeda48055456dcdb` | 12,077 | 271 | 2026-12-10 08:35 |
| `[CI93]` | `a0959dd611eaca3aaa8032b4d6faf615` | 6,844 | 169 | 2026-12-10 07:54 |
| `[CI94]` (**ungated**, §0.2) | `a8d864d9332d27d34acbaf7be469bb85` | 6,816 | 170 | 2026-12-10 08:4x |

### 8.2 Round-29 gate archive — `research/gate-logs-2026-12-10-round29/`

| key | md5 (full) | bytes | lines |
| :--- | :--- | ---: | ---: |
| `A296CutFreeSurvivorType.summary` | `99a131953ddf23f50299041cf04e66da` | 2,518 | 33 |
| `A296CutFreeSurvivorType.gate.txt` | `e554a8e597c23f800af9589dc297f305` | 1,122 | 13 |
| `BP143NonMonotonePortQuantity.summary` | `c339812a78212fde7011823e19b1937d` | 2,378 | 35 |
| `BP143NonMonotonePortQuantity.lean.log` | `03fb0347e7f15c25f6ee80e6b8de17d8` | 1,310 | 16 |
| `CaseI93SecondFamilyWitness.summary` | `b9e5056926c144b8fb7df61f55860be5` | 1,453 | 28 |
| `CaseI93SecondFamilyWitness.lean.log` | `2f0ebcdcc6d605d1b62f5a5f8a406817` | 702 | 9 |
| `S100FinalHeadingCountDetermined.summary` | `becb2bde7247387837a145210b1cebed` | 3,356 | 44 |
| `S100FinalHeadingCountDetermined.lean.log` | `5c4712a25ac9fdb2cfa406ff314ffeb3` | 1,544 | 19 |
| `S101SurvivorCountStratification.summary` | `d44a00e8927eb53950769b4116e8f2ca` | 6,331 | 95 |
| `S101SurvivorCountStratification.lean.log` | `f5da6845234f1bc3d9e9ded496bad547` | 4,825 | 72 |
| `S102BotOccupiedArcWordDecision.summary` | `171b7b3f255586541e7c9f59c2a4b7b6` | 2,246 | 33 |
| `S102BotOccupiedArcWordDecision.lean.log` | `8bb9c4a1e1175addfe7035acdd9683f7` | 1,057 | 12 |
| `F9_CENSUS.summary` | `cb689fa05afd0cbcdd2c5831cdfefc5a` | 2,860 | 42 |
| `F9_CENSUS_LEAD_RUN.txt` | `4ad18de8d7d6037099d6fd8c93ad7e62` | 23,817 | 312 |
| `GATE_TOOL_LEAD_RUN.txt` | `6d8bf7ba044a83f54b3e5ad94d1647dd` | 4,261 | 45 |
| `INDEX.LANE-F8.tsv` | `345793322885b530933fd8be4552854d` | 1,261 | 8 |

**`INDEX.LANE-F8.tsv` is 8 lines, i.e. a header plus seven data rows — exactly the seven
modules of the batch recorded in `GATE_TOOL_LEAD_RUN.txt`.** It is not a durable index of the
fourteen round-28 modules; delta 1 §0.4's warning about `INDEX.tsv` truncation applies unchanged, and every ratio
in §1–§2 above is read from a per-module `.summary` or a `.lean.log`.

### 8.3 Tools, reports and papers cited

| key | md5 (full) | bytes | lines | mtime |
| :--- | :--- | ---: | ---: | :--- |
| `[GATE29]` | `05ddac1967dbf6a85d95afeef9dc5c8b` | 77,247 | 1,860 | 2026-12-10 08:02 |
| `[GATE29DOC]` | `e03da50a551bfcde55efe7146f6b1c49` | 12,714 | 235 | 2026-12-10 08:03 |
| `[F9C29]` | `d4bdce934790e36f11bf8f4d4fd779b0` | 70,172 | **1,483** | 2026-12-10 08:08 |
| `[F9-29]` | `f954e906b49137225b9dbbd745f3835f` | 17,670 | 250 | 2026-12-10 08:09 |
| `[DELTA1]` | `9df17258de5cfd40918795c764a73fc6` | 49,732 | 679 | 2026-12-10 07:58 |
| `[STATE]` (at 08:51) | `6eef1e41b094f057e3c43966a1f0ca0a` | 888,074 | 5,876 | 2026-12-10 08:51 |
| `[STATE]` (at 08:54, current) | `a30074f46808acce5c7387b20e8191da` | 892,446 | 5,896 | 2026-12-10 08:54 |
| `[F8-28]` | `cec0e0d53e6b0afae6c64e7732bc4892` | 31,099 | 400 | 2026-12-10 04:00 |
| `[CAPBFS]` | `bad45bbafdd5f0371864eb860e4fdebd` | 19,035 | 393 | 2026-12-10 01:02 |
| `[DAYTONA]` | `1eceb379e12ad347c877b4c8de565a65` | 35,440 | 487 | 2026-12-09 23:01 |

### 8.4 Modules re-graded or cited by round 29 (round-27/28 bytes, unchanged)

| key | md5 (full) | bytes | lines |
| :--- | :--- | ---: | ---: |
| `[S93]` | `99b2c17162edf27136afe32644ef6901` | 51,456 | 2,235 |
| `[S95]` | `6e2b6452070cd3e093a65ee57253708d` | 15,247 | 309 |
| `[S96]` | `8314909dab0b83283cfeca76a019c0a1` | 9,521 | 198 |
| `[S97]` | `8c376cb80b16b3b68c4ec1919ff483e4` | 21,310 | 402 |
| `[S98]` | `7e96c129945de0cc59ece830eaa2ed62` | 17,414 | 353 |
| `[S99]` | `c34a273668d79d121ce4b1265c1095ca` | 11,055 | 232 |
| `[A295]` | `021b511a6a990051ff0bd933812ce92f` | 16,715 | 339 |
| `[R138]` | `c2230479200d46c5c97b1ed9d08189fc` | 21,951 | 451 |
| `[B149]` | `5a54e85c7395fa91d330aeaa227f3158` | 8,714 | 178 |
| `[CI91]` | `9a3470105dc5d4962238041cb8bc23b8` | 166,012 | 2,352 |
| `[CI91b]` | `2ed100ba3fd3069ffbaed543bfbbe66a` | 39,845 | 551 |
| `[CI92]` | `d292fdd7c1393b3c1b6b7ef5522e2f7e` | 6,809 | 166 |
| `[S92]` | `b9050fb9e5a009256c829c0aa5654321` | 19,640 | 401 |

The first twelve equal delta 1 §8's digests, i.e. **round 29 moved none of the files it
re-graded**. `[S92]` is added here only because §3(a) cites its private-declaration count, which I
measured for this file (16 theorems / 12 prints / 5 private, `b9050fb9`).

### 8.5 Round-28 summaries whose verdicts §6 L1/L9 count

| summary | md5 (full) | bytes | lines | `GATE_VERDICT=` |
| :--- | :--- | ---: | ---: | :--- |
| `A295CutFreenessWidthStructure.summary` | `01ee4b50cdd4da18a8ed48c99c589908` | 2,807 | 46 | `PASS` |
| `B149PvUpToWordDescent.summary` | `be165391d9b57c42297239566d002a88` | 1,787 | 34 | `PASS` |
| `S95SeamLayerPhaseCountExact.summary` | `8ac7d35102390c469c7eaa2b1b0a42f3` | 2,370 | 41 | `PASS` |
| `S96PrunerSurvivorCompleteness.summary` | `b592c5e3c806fde906d235765d9a2a0f` | 1,115 | 25 | `PASS` |
| `S97RankParityBPlusTwoFour.summary` | `b77a2b672bd27f25a10083f506658815` | 2,199 | 39 | `PASS_PARTIAL` |
| `S99StaircaseNetXWitness.summary` | `6317cb132934c6cfe952e725207c6302` | 2,410 | 42 | `PASS` |
| `CaseI91SeventeenthFamilyClasses.summary` | `99250225689bc7cd425f49b872fdb41d` | 5,902 | 72 | `PASS` |
| `CaseI91bSeventeenthFamilyClassesTail.summary` | `58f2b11cf3a342a94243f0472a8386ff` | 1,397 | 23 | `PASS` |
| `CaseI92SeventeenthFamilyWitness.summary` | `980ac2aa0eb753482ca6fddfa2f2fcc4` | 1,070 | 26 | `PASS` |
| `Round138RankOneEvenSeparationGate.summary` | `4dd63e3c660bb801a68261ba2779ce5a` | 2,683 | 42 | `PASS_PARTIAL` |

**Seven round-28 `.summary` files carry `GATE_VERDICT=PASS`** (`A295`, `B149`, `CaseI91`,
`CaseI91b`, `CI92`, `S95`, `S96`) — plus `S99`'s, which is the one the "first full `PASS`"
sentence was written about. §6 L1 is that count, and it is the reason L2 falls with it.

### 8.6 Re-derivation, one line each

* Ratios: `grep -cE '^(private |protected )?(theorem|lemma) ' FILE` against
  `grep -cE '^#print axioms' FILE`, never one without the other.
* `def : Prop` (arity-aware): `grep -nE '^\s*(noncomputable )?def +\w+.*: *Prop' FILE`.
* Verdicts: read `GATE_VERDICT=` **and** `GATE_TOOL=` in the same `.summary`; a missing
  `GATE_TOOL=` is `[?]` (§0.3, §3d).
* The histogram: parse `def survivors24_c*` out of `[S93]` (61 defs), collect every hex literal,
  `bin(m).count('1')` each into 25 bins → `[0,0,0,0,25,0,116,0,341,0,531,0,307,0,106,0,14,0,4,0,
  0,0,0,0,0]`, `sum = 1444`, `distinct = 1444`.
* Daytona: `find research/daytona-2026-12-08 -type f -printf '%TY-%Tm-%Td %TH:%TM %p\n' | sort -r
  | head`; `grep -c 'result=s UNSATISFIABLE' sat_results.log`; `grep -c '\] START'` minus
  `grep -c '\] DONE'`; `find . -iname '*.lrat' -o -iname '*.lpr' | wc -l`.
* `[A296]`'s print rows: `grep -c '^#print axioms'` = **18** against `theorems_declared=17` —
  the difference is `def a296_cutFreeCountingObligation` at `:247` (§6 L7).
* P6: `find . -name '*R139*' -o -name 'Round139*'` → empty; `ls scratch-codex/persist-c/` → no
  `Round139*`.

---

## 9. The sentence this delta licenses

> **Round 29 bought one pruner conjunct as a theorem with an `rfl` split (`[S100]`, final heading
> `= (.right)^[P+2c]·north`, 19/19, 8 rows axiom-free), one exact kernel histogram over
> `[S93]`'s materialised 1,444-mask survivor list in which all 1,444 in fact have even popcount
> and 0 odd without that parity being a theorem about words (`[S101]`, 72/72), a finite type of
> all length-`L` cut-free words where `A295` had said none was statable, measured at
> `688/1024` for `L = 10` and **only** at `L = 10` (`[A296]`, 17/17 + 1), the round-27 B′
> retirement rule as a theorem for an arbitrary `f` whose admissible class turns out to be
> inhabited by the net turn angle the campaign already used (`[BP143]`, 16/16, no `choice`), the
> bottom-layer phase count with 2D positions removed and headings retained (`[S102]`, 12/12,
> `defs_prop=0/1`), a second kernel inhabitant of a family-17 class on one of the two classes
> with no `t = 4` inhabitant (`[CI93]`, 9/9, 7 rows `[]`), and a census that re-derives its own
> `phi86` advance from the `.lean` text with `CHANGED = 0` against round 28 — while closing **no**
> front, deciding **no** `def : Prop` obligation, leaving the `2^24` enumeration exponential,
> leaving 70 of 72 family-17 classes on the evidence tier with `cap86` BFS-derived, leaving one
> dispatched lane with no deliverable at all, and resting on a GPU campaign whose newest artifact
> has not moved since `2026-12-09 23:01`, which is the seventh round in which that is true and
> is not a result.**

**End of delta 2.** Rounds ≤ 29 only. Every number above is a byte measurement or a row in an
archived artifact; every disagreement with round-29 prose is in §6 rather than silently resolved;
every sentence I could not check is in §7 with the artifact that would settle it. Re-read this
file when `[CI94]` is gated (§7 U4), when `[A296]`'s axiom rows are archived (§7 U3), and when
`s100_survivor_popcount_even` lands (§7 U7) — the last of those turns §4.2's **measured** 1,444 /
1,444 into a **proved** necessary condition, and until it lands the two words must not be swapped.
