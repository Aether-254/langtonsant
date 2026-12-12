# Preprint v11 — Appendix R, delta 1: round 28 absorbed

**Lane:** F10, round 29 (paper / delta). **Owned file:** this one only.
**Snapshot:** `2026-12-10 04:12 +08:00`. Every number below was read off the bytes on this
checkout (`release/v0.1-2026-12-08`) at that second — `md5sum`, `stat -c %s`, `wc -l`,
`grep -c`, and the gate artifacts inside `research/gate-logs-2026-12-10-round28/`. Nothing is
copied from a lane report, from the Lead's brief, or from
`research/PREPRINT_V11_ROUTE_LEDGER.md` (`d2d1ee0f`, 693 lines, 49,652 B, 12-10 04:00).

**What this document is.** The delta that appendix R (`d2d1ee0f`, rounds ≤ 27) cannot carry:
round 28's ten gated lanes, absorbed **with their scope limits intact**, in the same key
discipline — a citation key of `(path, mtime, md5-8, lines, theorems, prints, def:Prop)`, no
bare module name anywhere, every table row citing a killing or establishing declaration, and
an explicit register of what is unverified and what would verify it.

**What it is not.** Not a release. No preprint posted, no tag, no GitHub Release, no Zenodo
call, no DOI touched, no `.lean`/`scripts/` file written or built, no `lake build`, no `gh`.
It makes **no claim that any front is closed**, and the word "proved" never appears below
against a `def : Prop`, a `decide` instance, an inherited axiom list, or a BFS census.

---

## 0. How to read this delta

### 0.1 Scope tags (inherited verbatim from appendix R §0.1)

`[K]` kernel theorem · `[K0]` kernel, axiom-free · `[KD]` kernel whose content is a finite
`decide` · `[O]` open `def … : Prop` · `[E]` external computation, outside the kernel ·
`[P]` port-system / abstract-integer tier, **not** a `Nat → Bool` word · `[F]` failed artifact
· `[?]` self-reported verdict, no tool record (new tag, §0.3).

**`def : Prop` is never counted as a theorem.** Every module prints five numbers here:
theorems (all `theorem`/`lemma` declarations, `private` included), `#print axioms`
directives, printed **theorems**, `def : Prop` declarations, and — where it matters — how many
of those `def`s are *parameterised predicates* rather than nullary obligations (appendix R
§5.3's taxonomy, which round 28 tests harder than any round did; §6 L6).

### 0.2 Citation key — round-28 modules and the round-27 modules round 28 re-gated

| key | path | mtime | md5 (8) | lines | thm | prints | `def:Prop` |
| :--- | :--- | :--- | :--- | ---: | ---: | :-: | :--- |
| `[S96]` | `scratch-codex/persist-b/S96PrunerSurvivorCompleteness.lean` | 12-10 03:57 | `8314909d` | 198 | 7 | 7 | 2 (nullary) |
| `[A295]` | `scratch-codex/persist-a-width/A295CutFreenessWidthStructure.lean` | 12-10 03:55 | `021b511a` | 339 | 27 | 27 | 1 (predicate) |
| `[S97]` | `scratch-codex/persist-b/S97RankParityBPlusTwoFour.lean` | 12-10 03:59 | `8c376cb8` | 402 | 12 | 12 | 1 (nullary, printed) |
| `[S98]` | `scratch-codex/persist-b/S98BotOccupiedWordCharacterization.lean` | 12-10 03:56 | `7e96c129` | 353 | 15 | 11 | 1 (predicate) |
| `[S99]` | `scratch-codex/persist-b/S99StaircaseNetXWitness.lean` | 12-10 04:01 | `c34a2736` | 232 | 16 | 16 | 0 |
| `[R138]` | `scratch-codex/persist-c/Round138RankOneEvenSeparationGate.lean` | 12-10 04:04 | `c2230479` | 451 | 15 | 15 | 2 (predicates) |
| `[CI92]` | `scratch-codex/persist-d/CaseI92SeventeenthFamilyWitness.lean` | 12-10 03:54 | `d292fdd7` | 166 | 9 | 9 | 0 |
| `[A294]` | `scratch-codex/persist-a-width/A294BlockAppendCertificate.lean` | 12-10 03:01 | `1b69dcd9` | 344 | 22 | 22 | 1 (predicate) |
| `[B149]` | `scratch-codex/persist-bprime/B149PvUpToWordDescent.lean` | 12-10 02:54 | `5a54e85c` | 178 | 8 | 8 | 0 |
| `[S95]` | `scratch-codex/persist-b/S95SeamLayerPhaseCountExact.lean` | 12-10 03:05 | `6e2b6452` | 309 | 14 | 15 | 1 (nullary, printed) |
| `[R137]` | `scratch-codex/persist-c/Round137RankUsedWordDescent.lean` | 12-10 03:04 | `66452e22` | 416 | 15 | 15 | 2 (nullary) |
| `[CI91]` | `scratch-codex/persist-d/CaseI91SeventeenthFamilyClasses.lean` | 12-10 03:34 | `9a347010` | 2,352 | 60 | 60 | 0 |
| `[CI91b]` | `scratch-codex/persist-d/CaseI91bSeventeenthFamilyClassesTail.lean` | 12-10 03:29 | `2ed100ba` | 551 | 11 | 11 | 0 |
| `[S93]` | `scratch-codex/persist-b/S93PrunedEnvelopeKernelSliceP24.lean` | 12-10 02:57 | `99b2c171` | 2,235 | 63 | 63 | 2 (nullary) |
| `[S94]` | `scratch-codex/persist-b/S94SeamDisplacementMonotone.lean` | 12-10 03:04 | `b87bee3b` | 493 | 15 | 13 | 5 |
| `[R87]` | `scratch-codex/persist-c/Round87UndirectedFourMult.lean` | 12-09 01:34 | `bbf6674d` | 269 | 23 | 23 | 0 |

`thm` counts **all** `theorem`/`lemma` declarations at line start with optional
`private `/`protected ` prefixes, `private` included. The gap between `thm` and `prints` is
*all-declaration* coverage; §0.4 gives the public-only reading wherever the two differ.

**Two counting traps, both live in round 28, both defeated by the gate and not by `grep`:**
`grep -c '^theorem '` under-counts a file with `private theorem` (it misses `[S97]`'s 1 and
`[S98]`'s 4), and a plain `grep -c theorem` **over**-counts `[S96]` to 8 because its own
docstring says "the theorem (discharged exactly by …)" at `:49`. The gate blanks comments and
docstrings before counting (`[GATE28DOC]`:209), which is why the numbers above agree with the
`--- static ---` blocks and not with a naive grep.

### 0.3 Gate-record key — and the three summaries that are **not** tool records

`research/gate-logs-2026-12-10-round28/` holds 14 `.summary` files and 13 `.lean.log` files.
`scripts/gate_round28.py` (`5ff1f793`, 1,255 lines) **always** emits `GATE_TOOL=gate_round28.py`
(`[GATE28]:572`), a `--- static (source, comments/strings blanked) ---` block, and writes the
`.olean` **into the archive, never into the source directory** (`[GATE28DOC]`:33–34). Three of
the fourteen summaries have none of those three marks:

| summary | md5 (8) | bytes | `EXIT=` | axiom rows | verdict | `GATE_TOOL=` | static block | archive `.olean` |
| :--- | :--- | ---: | :-: | ---: | :--- | :-: | :-: | :-: |
| `[S96]` `S96PrunerSurvivorCompleteness.summary` | `b592c5e3` | 1,115 | 0 | 7 | PASS | **no** | **no** | **no** |
| `[A295]` `A295CutFreenessWidthStructure.summary` | `01ee4b50` | 2,807 | 0 | 27 | PASS | **no** | **no** | **no** |
| `[CI92]` `CaseI92SeventeenthFamilyWitness.summary` | `980ac2aa` | 1,070 | 0 | 9 | PASS | **no** | **no** | **no** |
| `[S97]` `S97RankParityBPlusTwoFour.summary` | `b77a2b67` | 2,199 | 0 | 12 | PASS_PARTIAL | yes | yes | yes |
| `[S98]` `S98BotOccupiedWordCharacterization.summary` | `3d20c3c2` | 2,545 | 0 | 11 | PASS_PARTIAL | yes | yes | yes |
| `[S99]` `S99StaircaseNetXWitness.summary` | `6317cb13` | 2,410 | 0 | 16 | PASS | yes | yes | yes |
| `[R138]` `Round138RankOneEvenSeparationGate.summary` | `4dd63e3c` | 2,683 | 0 | 15 | PASS_PARTIAL | yes | yes | yes |
| `[A294]` `A294BlockAppendCertificate.summary` | `88913ecc` | 2,792 | 0 | 22 | PASS_PARTIAL | yes | yes | yes |
| `[B149]` `B149PvUpToWordDescent.summary` | `be165391` | 1,787 | 0 | 8 | PASS | yes | yes | yes |
| `[S95]` `S95SeamLayerPhaseCountExact.summary` | `8ac7d351` | 2,370 | 0 | 15 | PASS | yes | yes | yes |
| `[R137]` `Round137RankUsedWordDescent.summary` | `d215e327` | 2,621 | 0 | 15 | PASS_PARTIAL | yes | yes | yes |
| `[CI91]` `CaseI91SeventeenthFamilyClasses.summary` | `99250225` | 5,902 | 0 | 60 | PASS | **no** | **no** | yes |
| `[CI91b]` `CaseI91bSeventeenthFamilyClassesTail.summary` | `58f2b11c` | 1,397 | 0 | 11 | PASS | **no** | **no** | yes |
| `[CI91]` `…PRE_SPLIT_0249_FAILURE.summary` | `0abef664` | 323 | **1** | 0 | (none) | **no** | **no** | no |

**Read the first three rows as class 3, not as a defect.** Each has an `EXIT=0`, a `.lean.log`
whose row count equals its print count, and a `.olean` **in the source directory** newer than
its source — `[S96]` src 03:57:45 / ole 03:58:22; `[A295]` src 03:55:38 / ole 03:56:11;
`[CI92]` src 03:54:27 / ole 03:54:59. So the **content** is covered and the module really
built after its last edit. What is missing is the tool's own fingerprint. Consequence, stated
as the rule rather than as an accusation: **those three verdicts are `[?]` — self-reported —
and the numbers in them are asserted, not parsed.** The ledger's class-4 rule ("a `.summary`
without `EXIT=` is not a verdict") gains a sibling: **a `.summary` with `EXIT=` but without
`GATE_TOOL=` is a verdict of unknown authorship.** §7 U4 says what closes it.

`[CI91]`/`[CI91b]` are the mirror case and a genuine improvement: re-archived in round 28 with
`EXIT=0`, 60 and 11 rows, `MD5_AFTER` equal to the current digest, and no static block because
they were recorded through the tool's `--reaudit` path. **This closes ledger §8 U1**
(`[CI91]`/`[CI91b]` "no `.summary` for either digest; the only one is `0b34fae7`/`EXIT=1`"):
the failure summary has been **renamed** to `…PRE_SPLIT_0249_FAILURE.summary`, so the stale
record can no longer be joined to the current bytes by a tool that picks the only `.summary`
present — which was exactly the mechanism behind ledger §6.5's misleading `FAIL` row.

### 0.4 `INDEX.tsv` is not durable — one row survives, not fourteen

On disk at 04:12, `research/gate-logs-2026-12-10-round28/INDEX.tsv` and
`INDEX.LANE-F8.tsv` are both **2 lines / 236 B / md5 `f2a5d795`**, i.e. a header plus **one**
data row (`[R138]`). Three writers have passed through the shared archive since the tool's
first run (the five-module default run quoted in `[GATE28DOC]`:41–47, the eight-module F8 run,
and the `[R138]` run), and each truncated the index. The tool documents the hazard
(`[GATE28DOC]`:243) and round 28 fired it. **Consequence for citation: the fourteen-row index
does not exist on this checkout; cite the per-module `.summary`, which is per-file and stable.**
The 14-row ratios quoted in §1 below are read from the `.summary` files and from
`[GATE28DOC]`:44–49, not from `INDEX.tsv`.

### 0.5 Tools, reports and archives cited

| key | path | md5 (8) | lines | bytes | mtime |
| :--- | :--- | :--- | ---: | ---: | :--- |
| `[GATE28]` | `scripts/gate_round28.py` | `5ff1f793` | 1,255 | 51,171 | 12-10 03:58 |
| `[GATE28DOC]` | `research/GATE_TOOL_ROUND28.md` | `06389b20` | 262 | 16,912 | 12-10 04:00 |
| `[F8CENSUS]` | `scripts/fam17_witness_census_round28.py` | `4f86e20f` | 1,629 | 67,696 | 12-10 03:57 |
| `[F8-28]` | `research/F8_ROUND28.md` | `cec0e0d5` | 400 | 31,099 | 12-10 04:00 |
| `[LEDGER]` | `research/PREPRINT_V11_ROUTE_LEDGER.md` | `d2d1ee0f` | 693 | 49,652 | 12-10 04:00 |
| `[DAYTONA]` | `research/daytona-2026-12-08/SUMMARY.md` | `1eceb379` | 487 | 35,440 | 12-09 23:01 |

---

## 1. The round-28 delta, with what each lane licenses and what it does **not**

Ten lanes, one row each. The archive carries **fourteen** `.summary` files because six
round-27 modules were re-gated into the same directory (§0.3, row D10). The table is the
delta; §2 is the argument; §6 is where the Lead's summary prose and the bytes disagree.

| # | lane | keys | ratio (thm/prints) | tag | **does not license** |
| :-: | :--- | :--- | :--- | :--- | :--- |
| D1 | pruner window-locality | `[S96]` | 7/7 (7 public, 0 priv, 2 nullary `def:Prop`) | `[K]`+`[KD]`+`[O]`×2 | "the `2^24` enumeration is irreducible" |
| D2 | width structure law | `[A295]` | 27/27 | `[K]`×17, `[K0]`×10 | "`NoCutBelow M` is a monotone threshold in the width" / "the `C^L` count is statable" |
| D3 | rank parity in `B+2`/`B+4` | `[S97]` | 11/12 theorems + 1 printed `def` | `[K]`+`[O]` | "`ResidualGapThree` is refuted" |
| D4 | `BotOccupied` word level | `[S98]` | 11/15 (4 priv unprinted) | `[K]`+`[O]` | "`BotOccupied` is now word-level / decomposed" |
| D5 | `staircaseNetX` witnesses | `[S99]` | 16/16 (0 priv, 0 `def:Prop`) | `[K]`+`[KD]` | a `∀`-quantified layer law |
| D6 | rank-1 even separation | `[R138]` | 15/15 (+2 predicates) | `[K]`+`[O]` | "the rank-1 corridor is closed" |
| D7 | family 17 first `∃` | `[CI92]` | 9/9 (7 axiom-free rows) | `[K0]`×7, `[K]`×2 | "family 17 is witnessed" (1 of 72) |
| D8 | gate tool | `[GATE28]`+`[GATE28DOC]` | `SELFTEST_PASS=28/28` | tooling | "a `PASS` means the theorem is the one the round wanted" |
| D9 | witness census | `[F8CENSUS]`+`[F8-28]` | 72/72, `SELFTEST_PASS=83/83` | `[E]` | "the 72 classes are kernel-inhabited" |
| D10 | round-27 re-gate | `[A294]` `[B149]` `[S95]` `[R137]` `[CI91]` `[CI91b]` | 22/22, 8/8, 14/14, 15/15, 60/60, 11/11 | `[K]` | that `[S93]`/`[S94]` are re-gated (§7 U9) |

**The one thing the delta changes about the campaign's shape**, and the only sentence a
referee needs: *round 28 produced no closure, one first inhabitant, one first refutation of a
technique's own shortcut, one vocabulary correction, and a sixth independent route proved
equivalent to the open problem.*

---

## 2. Per-lane detail

### 2.1 `[S96]` — the pruner's window shortcut is dead; the count is untouched

**Established.** `[S96]`:88 `s96_prunePrefix_locality` — the correct window is `W = P`, by
`S87.prunePrefix_congr` at width `24`. `[S96]`:104 `s96_finalHeading_sensitive_last_bit` —
`(wordTrace w P).2 ≠ (wordTrace (flip bit P−1) P).2` for every `P > 0` and every `w`: the
final heading, hence `candidateGeom`, hence `prunePrefix`, **reads bit `P−1`**, because the
last move of the walk is `turn (w (P−1)) ·`. `[S96]`:144 `s96_pruner_not_window_local` — an
explicit `∃` pair at `P = 24`: `s96_witnessA` (`= S87.maskWord 0x2842`, `:129`) and
`s96_witnessB` (same word with bit `23` flipped, `:133`) agree on `[0, 23)` and disagree under
`S87.prunePrefix 24 12`; `[S96]`:136 `s96_witness_prunePrefix` is `decide +kernel`, giving
`true ∧ false`. `[S96]`:154 `s96_window_is_exactly_P` — locality holds at `W = 24` and its
negation holds at `W = 23`, i.e. the derived window is **exactly** `P`.

**Scope.** `[S96]`:25–27 states the result as "the `2^24` completeness enumeration is
**irreducible by this route**" and immediately fixes the quantifier: "no `2^W`-sized `decide`
chunk (for `W ≤ 20`, or even `W ≤ 23`) can discharge `survivorComplete 24 12 survivors24`."
The qualifier *by this route* is load-bearing. **What is refuted is bounded-window locality at
`W < P`.** A symbolic characterisation of the survivor set, a symmetry quotient, a
`2^24 = (2^{12})^2` split-and-join, and any count-based argument are all untouched by this
file. Drop the qualifier and the sentence becomes false.

**Its two obligations are honestly bare.** `[S96]`:170 `s96_survivorComplete_24 : Prop` and
`[S96]`:174 `s96_no_consistent_word_24 : Prop` are `def : Prop`, never asserted; the only
conditional is `[S96]`:181 `s96_no_consistent_word_24_of_complete (h : s96_survivorComplete_24)`.
These are the **only two nullary round-28 obligations** in the sense of appendix R §5.3 — and
they are the two the gate did *not* flag (§6 L6).

**Gate.** 198 lines, 7 theorems, 7 prints, `EXIT=0`, `WALL_S=1`, 0 `sorryAx`; summary
`b592c5e3` is `[?]` (§0.3).

### 2.2 `[A295]` — a vocabulary correction, not a threshold theorem

**Established.** `[A295]`:151 `noCutBelow_of_ne_halfWidth` — for a block of half-width `H`,
`NoCutBelow M B` holds for **every** `M ≠ H`, because a width-`M` cut needs a matched
width-`(M−k)` suffix while the width-`k` suffix of a half-width-`H` block has half-width
`H−k` (`[A295]`:142 `halfWidth_suffBlock`), so matching forces `M = H`. Therefore the `M`
parameter of `NoCutBelow` is **not a monotone threshold**; it is informative only at `M = H`.
The literal monotonicity `M ≤ N → NoCutBelow N B → NoCutBelow M B` is **false**, refuted
non-vacuously at `(N, M) = (6, 5)` on `n10CutOneWitness`: `[A295]`:186
`noCutBelow_not_monotone_witness`, `[A295]`:191 `noCutBelow_mono_fails` (a genuine `¬∀`).
`[A295]`:103 `cutFreeBelow_mono` is the true direction and it is for the *prefix* predicate
`CutFreeBelow` (`[A295]`:85), with `[A295]`:129 `cutFreeBelow_reverse_mono_fails` at width
5→6. The one unconditional ceiling is `[A295]`:204 `cutFreeBelow_implies_noCutBelow`
(prefix-form ⇒ cut-form, every width), generalising `[A294]`'s `M = 5` version; the *candidate
identification* `CutFreeBelow n ↔ NoCutBelow (n+1)` is **false**, `[A295]`:243
`cutFreeBelow_iff_noCutBelow_succ_fails`, and `[A295]`:253 `noCutBelow_not_implies_cutFreeBelow`
closes the converse. The census is `[A295]`:262–289: `allEightCutFree10.length = 8`, `Nodup`,
`countP n10CutVerdictDec = 8` — **a count over a materialised list of 8, not a classification
of words.**

**Scope.** `[A295]`:54–56 names its own gap: "any `C^L` counting bound over all length-`L`
words (the vocabulary has no finite type of 'all words of length L', only the materialised
survivor lists)." That is `[O]`-shaped and unstatable **as of these bytes**: you cannot write
the theorem until a finite type of length-`L` words exists. The `∃` witnesses
(`[A295]`:291–299) are `[K0]` non-vacuity, not a law. This lane measures; it does not
universalise. `[A295]`'s summary self-labels `ROUND=28 LANE=P5` (§6 L5).

**Gate.** 339 lines, 27 theorems, 27 prints, 10 axiom-free rows, `EXIT=0`, `WALL_S=6`;
summary `01ee4b50` is `[?]`.

### 2.3 `[S97]` — the parity obstruction is complete *inside* the bundle, and that is the bad news

**Established.** `[S97]`:150 `s97_s5_rank_even_of_white_s0` and `[S97]`:234
`s97_s1_rank_even_of_black_s0` are the two `B+2` branches (`s₅` forced white / `s₁` forced
white ⇒ `stableRank % 2 = 0`); together they are the complete `B+2` rank-parity obstruction.
`[S97]`:186 `s97_residual_s5_rank_even` is the residual-level assembly — and its hypothesis
list *is* the `Branch3B6Corridor` bundle. **So the obstruction is complete inside the bundle
and is not a refutation of `ResidualGapThree`.** `[S97]`:280 `s97_rankParity_iff_lower_gate`
proves the parity route's single remaining input is `SeventhSuccRankOdd P w u ↔ npk7 P u = e`,
i.e. `nextPhase⁷ u = e`, i.e. the same name every other route lands on; `[S97]`:305
`s97_blackV_obligation_iff_not_residual` then identifies the whole obligation with
`¬ ResidualGapThree` by quoting `[S94]`:360's `s94_blackV_obligation_iff_not_residual`.
`[S97]`:319 `def s97_rankParity_kill_open : Prop` is the nullary obligation and **is printed**
(`#print axioms` row exists), so this one is `[O]` with an axiom record.

**Scope.** Not "the rank-parity route closed the gap". The route *terminated on its own open
problem* — the same failure mode appendix R §7.2 rule 4 names. The two axiom-free rows in the
gate belong to the printed `def` and to one theorem.

**Gate.** 402 lines, 12 theorems (11 public + `private en_gate_black` at `[S97]`:130), 12
prints, `EXIT=0`, `WALL_S=0.72`, verdict `PASS_PARTIAL` for exactly one reason:
`unprinted_theorems=en_gate_black`. That private helper is the campaign's cleanest case for §3.

### 2.4 `[S98]` — a rename into the simulation, plus one genuinely new lemma

**Established, and this is the honest reading.** `[S98]`:108 `botOccupied_iff_upDepartures_eq_m`
is literally two rewrites: `rw [S43.botOccupied_iff_botPhases_eq_m h hm hd]` then
`rw [S49LayerLowerBound.botPhases_eq_up_of_layer_zero hlv]`. It is a **rename**, because
`upDepartures` is defined over `wordPos` — the ant simulation — so the right-hand side *is* the
object it is supposed to replace. `[S98]`:120 `botOccupied_iff_botFluxOccupied` then names the
`def` `[S98]`:101 `BotFluxOccupied` as that same side; `[S98]`:129 and `:139` are the
`downDepartures` and `visitCountOnLayer` spellings. Downstream **must not** say
"`BotOccupied` is now word-level": `[S98]`:58–61 says why — the predicate still mentions
`botLayer P w`, so evaluating it still needs the layer profile.

**What is actually new.** (i) `[S98]`:221 `private downDepartures_even_layer_split` — the one
real lemma, **37 lines (`:221`–`:257`) statement included**, list-filter algebra over
`filter_or_length_of_disjoint` (`[S98]`:194). (ii) `[S98]`:265 `botOccupied_whiteS_add_blackN_eq_m` —

> `BotOccupied → whiteSouthOnLayer(B+1) + blackNorthOnLayer(B+1) = m`

— an **unconditional additive necessary condition**: it needs no `ResidualGapThree`, only that
`B+1` is an even layer so its descents split into white `S→W` and black `N→W`. (iii)
`[S98]`:287 `botOccupied_whiteS_eq_m_of_residual` re-derives `S95`'s sharpening under the
residual — the file itself calls it "a third independent confirmation of the corridor closure,
NOT a new reduction".

**Non-vacuity.** `[S98]`:297 `s98_stdHighway_botOccupied` — `S42.BotOccupied 2 104
stdHighwaySE`, with `[S98]`:311 recording `upDepartures(−1) = 2` and `botLayer = −1`.

**Gate.** 353 lines, 15 theorems (11 public + 4 private), 11 prints, `EXIT=0`,
`WALL_S=0.77`, `PASS_PARTIAL` for 4 unprinted theorems and 1 unprinted `def`.

### 2.5 `[S99]` — the first evaluations of `staircaseNetX`, and exactly what they are worth

**Established.** `[S99]`:170 `s99_netX_stdHighway_zero` — `staircaseNetX 104 stdHighwaySE 2 1
= 0`; `[S99]`:176 `s99_netX_stdHighway_nonzero` — `… 2 87 = 1`. These are the **first kernel
evaluations** of `[S94]`:162's `staircaseNetX` on any real word; before this lane every
`= 0` / `≠ 0` conditional in `[S94]` was a statement about a clause. `[S99]`:190
`s99_bottomSheet_zero_inhabited` is the first inhabitant of `BP130.BottomSheetDisplacement` on
the `= 0` side (via `[S94]`'s bridge, with `[S99]`:184–186 discharging the layer hypotheses);
`[S99]`:200 `s99_bottomSheet_nonzero_negated` gives the `≠ 0` side. General laws, all `P` and
all `w`: `[S99]`:111 `s99_netX_additive` (telescoping), `:104` `s99_netX_step`, `:136`
`s99_netX_range_formula` (exact signed `outDir` x-displacement sum), `:158` `s99_netX_bounded`
(`|netX| ≤ e − u` for `u ≤ e`).

**Ceiling, in the file's own words** (`[S99]`:34–45): no `∀`-quantified layer law — the layer
hypotheses are verified only at `u = 2`, `e = 1`, `e = 87` on the `P = 104`, `m = 2` standard
highway, **outside the `m ≥ 3` gap-three residual corridor**. A computed `= 0` does not
discharge `BP127.Branch3B6BlackVCase`, and does not give `BottomSheetDisplacement` in general.

**Gate.** 232 lines, 16 theorems, 16 prints, 0 private, 0 `def:Prop`,
`axiom_free_rows=0` (every theorem carries assumptions), `EXIT=0`, `WALL_S=8.54`,
**`GATE_VERDICT=PASS`**. It is the **sole round-28-new module** with an unqualified `PASS` on
a tool-parsed static block — not the campaign's first (§6 L2).

### 2.6 `[R138]` — the corridor narrows by one, then refutes its own commission

**Established.** `[R138]`:302 `r138_rank_one_counterexample_obstruction_N_ge_nine` sharpens the
rank-1 counterexample obstruction from `8 ≤ N` to **`9 ≤ N`** via `[R87]`:119
`four_mul_undirected_mult_le` (`4·(mult(u,v) + mult(v,u)) ≤ N + 3`, sharp at `undMult = 3`);
`[R138]`:318 `r138_counterexample_N_ge_nine_via_even_sep` re-proves the same `9 ≤ N` through a
**second, independent** route (`[R62]`+`[R82]`). The `N = 8` cell is eliminated twice over.
`[R138]`:246 `evenSep_productive_direction_iff_residual` proves the productive direction of
even separation **is** `[R137]`'s `r137_unicyclic_revisit_le_one_open` — the **sixth** route
proved equivalent to its own open problem. `[R138]`:263/:278 give the exact per-edge
decomposition: the gate `undMult ≤ 2` fails iff `EvenSep ∧ ThirdTraversal`.

**Refutation of its own commission.** `[R138]`:383 `evenSep_not_refutes_unicyclic`:
`rUsedUpTo tbBoard 9 = 1 ∧ revisitCount tbBoard 9 = 1 ∧ EvenSep tbBoard 9 (2,0) (3,0)` — even
separation coexists with `revisitCount = 1`, so the intended refutation does not exist. Two
`decide` leaves plus `[R138]`:371 `tb_evenSep_witness_9`.

**Scope.** `EvenSep` (`[R138]`:85) and `ThirdTraversal` (`[R138]`:92) are **parameterised
predicates**, so the `PASS_PARTIAL` they trigger is not a coverage defect (§6 L6). Nothing here
closes the rank-1 gate; the corridor narrows by one cell and the gate is named.

**Gate.** 451 lines, 15 theorems, 15 prints, 0 private, 5 axiom-free rows, `EXIT=0`,
`WALL_S=1.17`, `PASS_PARTIAL` for the two predicates.

### 2.7 `[CI92]` — 1 of 72, and the prose witness confirmed rather than replaced

**Established.** `[CI92]`:71–89 six hypothesis atoms of `case91_E_b1_r1` at
`(t, L, c) = (4, 35, false)`, each by `decide` on closed numerals, each with
`does not depend on any axioms`; `[CI92]`:114 `case92_E_b1_r1_inhabited : ∃ t L c, …` —
the campaign's **first kernel inhabitant** of a family-17 class hypothesis — **axiom-free**;
`[CI92]`:100 `case92_E_b1_r1_concl` (the imported conclusion at the same point) and
`[CI92]`:142 `case92_E_b1_r1_class_witness` carry `[propext, Classical.choice, Quot.sound]`,
which is **inherited** from `[CI91]`:188's `case91_E_b1_r1` and disclosed as such. The gate's
nine rows split exactly: **7 axiom-free, 2 inherited**.

**Round 27's prose was right.** `[CI92]`:51 records `a86 4 = 35`, `b86 4 = 31`,
`m86 4 = 0`, `cap86 4 = 97`, `k86 4 35 = 1` — matching the round-27 report, and the `decide`
leaves now confirm it in the kernel. **This is an upgrade of grade, not a correction of fact.**

**Ceiling.** 1 of 72 classes. The other 71 remain on the `[E]` tier of §2.9. `cap86` is
BFS-derived, not proved (`[CI92]`:29). None of the three assembly obligations (step closure,
drift bound, `case91_step_open`) is touched. The docstring's "No … `def : Prop`" is accurate:
the gate reports `DEF_PROP=0`.

**Gate.** 166 lines, 9 theorems, 9 prints, `EXIT=0`, `WALL_S=1`; summary `980ac2aa` is `[?]`.

### 2.8 `[GATE28]` — what the tool does, and the one axis it gets backwards

**Real and reproducible.** `SELFTEST_PASS=28/28 (positive=15 negative=13)` (`[GATE28DOC]`:197,
`:251`). The class-8 control is genuine, not a fixture: a six-line module in `/tmp/g28demo`
whose source contains **no `sorry` token** passes `-DwarningAsError=true` and Lean 4.36 still
emits `'demo_recovers' depends on axioms: [sorryAx]` after a failed `rw`, and the gate reports
`EXIT=1 SORRYAX_IN_LOG=1 printed=1/1 verdict=FAIL` — i.e. **100 % print coverage on a poisoned
declaration**. Comments and strings are blanked before static counting (`[GATE28]`:208), and
wrapped axiom lists are joined to the closing `]` before counting
(`[GATE28DOC]`:115, round 28's own first false defect). The tool caught the Lead's own ratios:
`[S98]` 11/15 and `[S97]` 11/12 both came from the tool, not from a lane.

**The defect it inherits.** `gate_round28.py` cannot tell a nullary obligation from a
parameterised predicate. It issued `PASS_PARTIAL` to `[A294]` (for `NoCutBelow (M : Nat)
(B : Block) : Prop`, `[A294]`:177), to `[S98]` (for `BotFluxOccupied (m P : Nat)
(w : Nat → Bool) : Prop`, `[S98]`:101), and to `[R138]` (for `EvenSep`/`ThirdTraversal`) —
**all vocabulary, by appendix R §5.3 and §6.4** — while `[S96]`, which holds the only two
nullary round-28 obligations, was issued an unqualified `PASS` (by hand, §0.3). The
`def:Prop` axis is therefore **inverted for round 28**: the three `PASS_PARTIAL`s are not
coverage defects and the one `PASS` is not clean. The fix is one line of taxonomy in the tool
(arity of the `def`'s telescope), and it is requested here, not assumed.

---

## 3. Methods: the `private theorem` ban, and the tested reason for it

**The rule.** A `theorem`/`lemma` declaration in a campaign `.lean` module is declared
**public**. `private` is reserved for index arithmetic that no cited statement depends on, and
if it is used it must be printed. Three round-28 modules honour the rule (`[S99]`, `[R138]`,
`[CI92]`: 0 private declarations each); two violate it (`[S97]` 1, `[S98]` 4) and both were
downgraded to `PASS_PARTIAL` **by the tool**, not by a reviewer.

**Why this is a trust measure and not a style preference.** Tested on this checkout at
`2026-12-10 04:10`, `lean 4.36.0` at `/root/lean-4.36.0-linux/bin/lean`, three files in
`/tmp/privtest` (a scratch directory, not the repository):

| form of the name, from **inside** the declaring file | result |
| :--- | :--- |
| `#print axioms hidden` | **works** — emits `'_private._stdin.0.hidden' does not depend on any axioms` |
| `#print axioms «hidden»` | **works** — same row, mangled name shown |
| `#print axioms _private._stdin.0.hidden` | `error(lean.unknownIdentifier): Unknown constant _private._stdin` + parse error |
| `#print axioms «_private._stdin.0.hidden»` | `error(lean.unknownIdentifier): Unknown constant «_private._stdin.0.hidden»` |

| form of the name, from **another module** (`import Mod`) | result |
| :--- | :--- |
| `#print axioms PrivTest.leak` (the public dependent) | **works** — `does not depend on any axioms` |
| `#print axioms PrivTest.secret` | `error(lean.unknownIdentifier): Unknown constant PrivTest.secret` |
| `#print axioms _private.PrivTest.0.secret` | `error(lean.unknownIdentifier): Unknown constant _private.PrivTest` + parse error |

**What this establishes, stated exactly.** (i) A `private` declaration **is** printable by its
short name, but **only from inside its own declaring file**. (ii) It is unnameable from
anywhere else in **every** form: short, mangled, and guillemet-quoted mangled all return
`unknownIdentifier`. (iii) Therefore a private helper that the file does not print is
**permanently unaddressable** by any downstream auditor — not merely unprinted. The printed
mangled form is not a usable handle either: unquoted it is parsed as a name path and fails at
the first split (`Unknown constant _private._stdin`), quoted it is one identifier that does not
resolve. **This is the tested justification, and it is narrower than the slogan.** The claim
"private declarations are unaddressable by `#print axioms`" is false as written — they *are*
addressable inside the file (§6 L7).

**What the ban buys, and what it does not.** It does **not** buy axiom-base visibility: axiom
use propagates transitively, so a public theorem that depends on a private helper already
prints that helper's axioms in its own row. What it buys is **statement coverage of the
denominator**: appendix R §6.3's `[S92]` shape, where the five unprinted declarations were the
exact layer the counting law rests on. `[S98]` reproduces the shape at
`downDepartures_even_layer_split` (`[S98]`:221) — **the module's one genuinely new lemma is
private, hence unprinted, hence outside the gate's field of view** — while its axiom set
survives only because `[S98]`:265's public theorem happens to depend on it. `[S97]`'s
`en_gate_black` (`[S97]`:130) is the same case with no public dependent named after it.

**Reproducible statement.** `grep -cE '^(private |protected )?(theorem|lemma) '` against
`grep -cE '^#print axioms'`, never one without the other, plus `unprinted_theorems=` from the
`--- static ---` block. For round 28 that gives `[S99]` `16 = 16`, `[A295]` `27 = 27`,
`[R138]` `15 = 15`, `[A294]` `22 = 22`, `[B149]` `8 = 8`, `[S95]` `14 + 1 def = 15`,
`[S96]` `7 = 7`, `[CI92]` `9 = 9`, `[S97]` `12 ≠ 12 − 1`, `[S98]` `15 ≠ 11`.

---

## 4. The route ledger, updated

### 4.1 Front B — five routes, five names, one proposition

The five dispatch names, and the declaration that collapses each to the next:

| # | name | collapsing declaration | verdict |
| :-: | :--- | :--- | :--- |
| B1 | `BP134P.SeventhSuccRankOdd P w u` | `[S94]`:316 `s94_ordering_inputs_equivalent` | ≡ B2 |
| B2 | `BP136.StaircaseSingleRiser P u e` | `[S94]`:325 `s94_whiteS0SeventhSucc_iff_staircaseSingleRiser` | ≡ B3 **by `Iff.rfl`** |
| B3 | `BP133.WhiteS0SeventhSuccIsLowerGate P w u e` | `[S97]`:280 `s97_rankParity_iff_lower_gate` | ≡ B2's spelling `npk7 P u = e` |
| B4 | `BP130.BottomSheetDisplacement` (`= staircaseNetX = 0`) | `[S94]`:248 `s94_bottomSheetDisplacement_iff_netX_zero`; `[S97]`:317 names all three spellings | ≡ B3 **by name only** (U7) |
| B5 | `BP127.Branch3B6BlackVCase` | `[S97]`:305 `s97_blackV_obligation_iff_not_residual`, quoting `[S94]`:360 | ≡ `¬ ResidualGapThree` |

B2 ≡ B3 **by `Iff.rfl`** is the strongest statement available in the system: those two names
are literally the same definition. A lane dispatched onto either one is dispatched onto both.
**B3 ≡ B4 is the one link I could not close from a declaration**: `[S97]`:317 asserts the three
spellings in a docstring and `[S94]`:248 gives the bridge `BottomSheetDisplacement ↔
staircaseNetX = 0`, but no single theorem I read states `nextPhase⁷ u = e ↔
BottomSheetDisplacement`. That gap is U7, and it is why B4's verdict says "by name only".
One name is now inhabited on both sides — `[S99]`:190 `… = 0`, `[S99]`:200 `… ≠ 0` — which
proves the *bridge is inhabited*, nothing about the corridor. The rule that follows is
appendix R §7.2 rule 1 unchanged, now with five verified aliases instead of three.

### 4.2 Front C — six routes, and the sixth refuted its own commission

`[R138]`:246's equivalence makes the productive direction of even separation exactly
`[R137]`'s open `r137_unicyclic_revisit_le_one_open`; the *opposite* direction is false, and
`[R138]`:383 witnesses the falsehood on `tbBoard` at `N = 9`. So Front C's count of routes
proved equivalent to their own open problem is now **six**. The one durable positive is the
corridor narrowing `8 ≤ N → 9 ≤ N`, proved **twice independently** (`[R138]`:302, `:318`), so
the elimination of the `N = 8` cell does not rest on a single proof.

### 4.3 Front A — the vacuity correction

`[A295]`:151 `noCutBelow_of_ne_halfWidth` is a **correction to the vocabulary of the front**,
and it must propagate: every earlier sentence of the form "uncuttable up to width `W`" that
relied on `NoCutBelow M` as a monotone family is either about `M = H` or **vacuously true**.
The admissible residues are `[A295]`:103 `cutFreeBelow_mono` (prefix predicate, true
threshold), `[A295]`:204 `cutFreeBelow_implies_noCutBelow` (the one unconditional ceiling), and
the 8-element census (`[A295]`:282), which is family-scoped. `[A295]`:191
`noCutBelow_mono_fails` is the refutation, and it is not vacuous: `(6, 5)` on
`n10CutOneWitness`.

### 4.4 Front B′ — the retirement rule, in one line

> **Only a word-level NON-monotone quantity is admissible as a B′ re-entry.**

Appendix R §7.2 rule 2 retired the port-voltage tier because a descent on a monotone count is
free and worthless. Round 28 supplies the positive form of that rule: `[S98]`:265's
`whiteSouthOnLayer(B+1) + blackNorthOnLayer(B+1) = m` is word-level and *not* monotone in any
layer parameter, which is why it counts as a new necessary condition while
`[S98]`:108's rename does not. A candidate that is word-level but monotone is retired on
arrival.

### 4.5 Front D — 1 of 72

`[CI92]`:114 makes **one** class's non-vacuity kernel-backed. 71 remain `[E]`. The grading
sentence that survives: *family 17's class list is 71/71 printed and 1/72 kernel-inhabited, with
the remaining 71 dependent on a census, and `cap86` BFS-derived rather than proved.* Anything
stronger — "family 17 is witnessed" — is false at this digest.

---

## 5. Daytona: `\SAT` unchanged, and a paused instrument is not a result

Verified on the bytes at `04:12`. **The newest file in `research/daytona-2026-12-08/` is still
`[DAYTONA]`** — `SUMMARY.md`, 35,440 B, 487 lines, md5 `1eceb379`, mtime
`2026-12-09 23:01:51 +0800`. `ls -t` returns it first; the next newest is
`DAYTONA_CROSSCHECK_ROUND23.md` at 12-09 22:56, and every `sat-logs/` entry is 12-08. **No
artifact in that tree has been written in the 5 h 10 m since 23:01.**

The verdicts, re-counted from `sat_results.log` (3,017 B, 12-08 23:44):

| quantity | bytes | note |
| :--- | :--- | :--- |
| `result=s UNSATISFIABLE` | **6** | P50, P62, P80, P70 via `kissat` (4); P64, P74 via `cadical` (2) |
| `result=s UNKNOWN` | **1** | `p104_parafrost_gpu`, 85,619 s |
| jobs started, no verdict | **8** | 21 `START` lines − 13 `DONE` lines |
| LRAT / LPR / DRAT files | **0** | `find` over the whole directory tree |
| files under `sat-logs/` | 38 | 16-byte `.out` shards, no banners |

**Grade `\SAT`, unchanged**, on `[DAYTONA]`:299's own words: "no … UNSAT proof object
(LRAT/LPR) was retained for any of the six UNSAT verdicts. These rows are `\SAT` in the …".
A `\SAT` row is a box-relative verdict with no checkable certificate.

What a paper may say, and nothing more: *one `816,100,200`-pair radius-≤-100 sweep in which
every pair locked into the standard 104-highway, and a bounded-box SAT campaign with 6
box-relative `s UNSATISFIABLE` verdicts (4 Kissat, 2 CaDiCaL of unrecorded version), 1
`s UNKNOWN`, 8 jobs with no verdict; **no LRAT/LPR was retained, so all six are `\SAT`-grade**;
no verdict is a statement about unbounded words, other drifts, or arbitrary finite initial
sets, and no Lean claim depends on any of it.*

Not citable for: "no highway of period `P` exists"; "`P = 104` has a verdict"; "the box is
alive" — a directory tree cannot say that either way (`[LEDGER]` §8 U8). **A GPU box that has
stopped producing is a paused instrument, not a result.** Its last write is a boundary of the
record, not evidence about the ant.

---

## 6. LEAD-PROSE-CORRECTIONS

Every item below is a place where the round-28 brief's prose and the bytes disagree. The bytes
win. Items 1 is numeric; 2–7 are scope.

**L1 — `[F8-28]` carries 15 `TIER: EVIDENCE` markers, not 11.**
`grep -o 'TIER: EVIDENCE' research/F8_ROUND28.md | wc -l` = **15**; `grep -c` = 15 (all on
distinct lines). The brief says 11. The file is `cec0e0d5`, 400 lines, 31,099 B.

**L2 — `[S99]` is not "the campaign's first FULL `PASS`".** Unqualified `PASS` on a
tool-parsed static block with `thm = prints`, 0 private and 0 `def:Prop` already exists for
`[CI91]` (60/60, `99250225`), `[CI91b]` (11/11, `58f2b11c`), `[B149]` (8/8, `be165391`) and
`[S95]` (14 theorems + 1 printed `def` = 15 rows, `8ac7d351`). `[S99]` is the **sole
round-28-new** module to reach that grade. Calling it the campaign's first discards four
existing full passes.

**L3 — `[S98]`'s "one real lemma" is one of the four *unprinted* declarations, and it is 37
lines, not ~60.** The brief's "11/15 prints, 4 private helpers" is right, and
`downDepartures_even_layer_split` is named as the module's one genuinely new lemma — but the
gate's `unprinted_theorems=` line lists it among the four, so **the real content has no axiom
row**. Its declaration plus proof occupy `[S98]`:221–257, i.e. 37 lines including the
statement, not the ~60 the brief attributes to it. The brief also omits that `[S98]` carries a
`def:Prop` (`BotFluxOccupied`, `[S98]`:101, unprinted); the gate's reason line names both.

**L4 — three of the ten lane verdicts are self-reports, and the brief's "EXIT=0 / 1 s / 6 s"
figures come from them.** `[A295]` (`01ee4b50`), `[S96]` (`b592c5e3`) and `[CI92]` (`980ac2aa`)
have no `GATE_TOOL=` line, no `--- static ---` block and no `.olean` in the archive, while
`[GATE28]`:572 always writes `GATE_TOOL=` and the tool writes oleans into the archive only.
Their content is corroborated (log rows = prints; source-directory `.olean` newer than source
by 30–33 s) but their verdicts are `[?]`. See §0.3 and §7 U4.

**L5 — "a lane P5 is trying to build that type concurrently; treat P5 as NOT landed" has no
referent on this checkout.** `[A295]`'s own summary self-labels `ROUND=28 LANE=P5`, and `find`
over `2026-12-10 03:50 – 04:20` for `*.lean` returns **exactly seven** files — `[CI92]`,
`[A295]`, `[S98]`, `[S96]`, `[S97]`, `[S99]`, `[R138]` — none of which builds a finite type of
length-`L` words. So `[A295]` **is** landed (339 lines, 27 theorems, `EXIT=0`, `WALL_S=6`) and
the "P5 not landed" instruction cannot be applied to it; the `C^L` bound is unstatable by
`[A295]`:54–56's own admission, not because a concurrent lane has not arrived.

**L6 — the gate's `def:Prop` axis is inverted for round 28, so three `PASS_PARTIAL`s are not
defects and one `PASS` is not clean.** `[A294]`'s `NoCutBelow`, `[S98]`'s `BotFluxOccupied`,
`[R138]`'s `EvenSep`/`ThirdTraversal` are **parameterised predicates** — the exact class
appendix R §6.4 retracted from the obligation list — yet they are the stated reason for three
`PASS_PARTIAL` verdicts; `[S96]`, holding the only two nullary round-28 obligations
(`:170`, `:174`), was given unqualified `PASS`. Downstream must not read `PASS_PARTIAL` as
"coverage defect" here, nor `PASS` as "no open obligations".

**L7 — the tested justification for the `private` ban is narrower than the slogan.** The brief
asks for "private declarations are unaddressable by `#print axioms`; both mangled and
guillemet names are `unknownIdentifier`". Measured (§3): `#print axioms hidden` **works**
inside the declaring file, and so does `«hidden»`; what fails is the mangled form (with or
without guillemets) and *every* form from another module. The ban stands — a private helper the
file does not print is permanently unaddressable **from outside** — but the reason must be
stated as intra-file printability plus inter-module unnameability, or a referee who tries
`#print axioms en_gate_black` in a copy of `[S97]` will reproduce a success and distrust the
document.

**L8 — `[S96]`'s own docstring already carries the canonical overstatement, qualified.** The
brief warns against "the `2^24` enumeration is irreducible"; `[S96]`:25 says it, but with
"**by this route**" immediately appended at `:26` and the quantifier spelled out at `:26–27`.
The file is careful. The overstatement is what a downstream summary makes of it. Quote
`[S96]`:25–27 in full or not at all.

---

## 7. UNVERIFIED register

Nothing below is used as a premise above. Each row names the exact artifact that would verify
it. Ten rows, as commissioned, plus the residual from L4 folded into U4.

| # | claim | why unverified | what would verify it |
| :-: | :--- | :--- | :--- |
| U1 | `cap86` is the class width used by `[CI91]`/`[CI92]` | `[CI92]`:29 says "`cap86` is still BFS-derived, not proved"; I read the claim, not the derivation | a `def cap86` with a kernel proof of the bound it is used as, replacing the BFS table in `research/FAM17_CAP_BFS.md` |
| U2 | a `C^L` counting bound over all length-`L` words is unstatable | `[A295]`:54–56's own admission; no finite type of length-`L` words exists anywhere on this checkout | a `Fintype` instance on `Fin L → Bool` (or a `Vector Bool L`) plus one printed count theorem over it |
| U3 | `s93_complete_24` / `s96_survivorComplete_24` / `s96_no_consistent_word_24` are open | they are bare `def : Prop` at `[S93]`:2150, `[S96]`:170, `[S96]`:174; nothing asserts them | one printed theorem of each exact statement, with an axiom row, in a new digest |
| U4 | `[A295]`, `[S96]`, `[CI92]` really ran `EXIT=0` as claimed | no `GATE_TOOL=`, no static block, no archive `.olean` (§0.3) — the content is corroborated, the verdict is `[?]` | re-run `python3 scripts/gate_round28.py <module.lean>` into a private `--archive`; expect `GATE_TOOL=gate_round28.py`, a static block, and an archive `.olean` |
| U5 | the axiom sets of `[S97]`'s `en_gate_black` and `[S98]`'s four private helpers | private and unprinted; unnameable from outside the file (§3, tested) | make them public and print them in a new digest; no external `#print` line can reach them as they stand |
| U6 | `[S99]` has no `∀`-quantified layer law | `[S99]`:34–45 says so; the layer facts are three `decide` leaves at `u = 2`, `e = 1`, `e = 87` | a theorem `∀ e, layer (wordPos w e) = botLayer P w + 1` under `ConsistentWord P w`, printed |
| U7 | all five Front-B names collapse to one proposition | `[S94]`:325 closes B2 ≡ B3 by `Iff.rfl` and I read it; **B3 ≡ B4 is asserted only in the `[S97]`:317 docstring**, and the `BP133`/`BP136` *definitions* live in modules I did not open | a printed theorem `WhiteS0SeventhSuccIsLowerGate P w u e ↔ BP130.BottomSheetDisplacement P w u e` (or the `nextPhase⁷ u = e` form), plus `#print` of the five definitions side by side |
| U8 | `[R138]`'s `9 ≤ N` is sharp at `undMult = 3` via `[R87]` | I read `[R87]`:119's statement, not its sharpness argument, and did not open `[R62]`/`[R82]` for the second route | a `decide` instance at `undMult = 2` showing `N = 8` is admissible, plus the `[R62]`/`[R82]` rows `[R138]`:318 cites |
| U9 | `[S93]` and `[S94]` build cleanly at these digests | ledger §8 U3 named six modules; round 28 re-gated four (`[S95]` `[A294]` `[B149]` `[R137]`) and `[CI91]`/`[CI91b]`, but the archive has **no** summary for `[S93]`/`[S94]` (`ls` shows neither) | two `.summary` files with `EXIT=0`, `md5_after` = `99b2c171` / `b87bee3b`, 63 + 15 rows |
| U10 | the 72/72 witness table is correct | `[F8-28]`:174 marks it `TIER: EVIDENCE` (15 such markers, L1); four independent code paths agree, none is the kernel | `[CI92]`-style `∃` modules for the remaining 71 classes; today 1 of 72 is kernel-backed |

**Two items I could not check at all, recorded rather than dropped:** the identity/version of
the CaDiCaL behind `P64`/`P74` (16-byte log shards, no banner — ledger U7, unchanged), and
whether the Daytona box is still provisioned (a directory tree cannot say — ledger U8,
unchanged).

---

## 8. Provenance appendix — full digests, so two same-named artifacts cannot be confused

Measured `2026-12-10 04:12`: `md5sum` (32 hex), `stat -c %s`, `wc -l`, `stat -c %y`.

| key | md5 (full) | bytes | lines | mtime |
| :--- | :--- | ---: | ---: | :--- |
| `[S96]` | `8314909dab0b83283cfeca76a019c0a1` | 9,521 | 198 | 2026-12-10 03:57 |
| `[A295]` | `021b511a6a990051ff0bd933812ce92f` | 16,715 | 339 | 2026-12-10 03:55 |
| `[S97]` | `8c376cb80b16b3b68c4ec1919ff483e4` | 21,310 | 402 | 2026-12-10 03:59 |
| `[S98]` | `7e96c129945de0cc59ece830eaa2ed62` | 17,414 | 353 | 2026-12-10 03:56 |
| `[S99]` | `c34a273668d79d121ce4b1265c1095ca` | 11,055 | 232 | 2026-12-10 04:01 |
| `[R138]` | `c2230479200d46c5c97b1ed9d08189fc` | 21,951 | 451 | 2026-12-10 04:04 |
| `[CI92]` | `d292fdd7c1393b3c1b6b7ef5522e2f7e` | 6,809 | 166 | 2026-12-10 03:54 |
| `[A294]` | `1b69dcd94cd3bf7b6be63d125cdf59db` | 16,551 | 344 | 2026-12-10 03:01 |
| `[B149]` | `5a54e85c7395fa91d330aeaa227f3158` | 8,714 | 178 | 2026-12-10 02:54 |
| `[S95]` | `6e2b6452070cd3e093a65ee57253708d` | 15,247 | 309 | 2026-12-10 03:05 |
| `[R137]` | `66452e22880f88e1fc7727c02be25352` | 18,752 | 416 | 2026-12-10 03:04 |
| `[CI91]` | `9a3470105dc5d4962238041cb8bc23b8` | 166,012 | 2,352 | 2026-12-10 03:34 |
| `[CI91b]` | `2ed100ba3fd3069ffbaed543bfbbe66a` | 39,845 | 551 | 2026-12-10 03:29 |
| `[S93]` | `99b2c17162edf27136afe32644ef6901` | 51,456 | 2,235 | 2026-12-10 02:57 |
| `[S94]` | `b87bee3b…` | 25,335 | 493 | 2026-12-10 03:04 |
| `[R87]` | `bbf6674d…` | 12,647 | 269 | 2026-12-09 01:34 |
| `[GATE28]` | `5ff1f7939e9a5ba706a8b3e1571c4aea` | 51,171 | 1,255 | 2026-12-10 03:58 |
| `[GATE28DOC]` | `06389b20c1d04860c0cb39689e8535bd` | 16,912 | 262 | 2026-12-10 04:00 |
| `[F8CENSUS]` | `4f86e20f8ae63a55bf7bc4145961f9f1` | 67,696 | 1,629 | 2026-12-10 03:57 |
| `[F8-28]` | `cec0e0d53e6b0afae6c64e7732bc4892` | 31,099 | 400 | 2026-12-10 04:00 |
| `[LEDGER]` | `d2d1ee0f…` | 49,652 | 693 | 2026-12-10 04:00 |
| `[DAYTONA]` | `1eceb379…` | 35,440 | 487 | 2026-12-09 23:01 |

**Archive `.olean` sizes and mtimes** (the discriminator that `wall=0s` is not, ledger §6.7):
`[S97]` 169,832 B @ 04:02:04; `[S98]` 223,048 B @ 04:02:03; `[S99]` 197,360 B @ 04:03:09;
`[R138]` 439,632 B @ 04:06:56. In the **source** directories only: `[A295]` 796,440 B @ 03:56:11;
`[S96]` 111,496 B @ 03:58:22; `[CI92]` 36,840 B @ 03:54:59 — the third mark of §0.3.

**Re-derivation, one line each.** Ratios: `grep -cE '^(private |protected )?(theorem|lemma) '`
against `grep -cE '^#print axioms'`. Verdicts: read `GATE_VERDICT=` **and** `GATE_TOOL=` in the
same `.summary`; a missing `GATE_TOOL=` is `[?]`. L1: `grep -o 'TIER: EVIDENCE' | wc -l`.
L4: `ls *.olean` in the archive against `stat` on the source directory. Daytona: `ls -t`,
`grep -c 'result=s UNSATISFIABLE' sat_results.log`, `find -iname '*.lrat' -o -iname '*.lpr'`,
and `grep -c '^\[' `START`/`DONE` lines for the 21 − 13 = 8. Private-name test: three files in
`/tmp/privtest`, `lean 4.36.0`, output transcribed in §3 — a scratch directory, not this repo.

---

## 9. The sentence this delta licenses

> **Round 28 added ten lane records — seven modules, a gate tool, a witness census, and a
> six-module re-gate — and closed no front: it refuted one technique's own shortcut
> (bounded-window locality at `W < P`), corrected one front's vocabulary (`NoCutBelow` is
> informative only at the block's own half-width), narrowed one corridor by a single cell
> (`8 ≤ N` → `9 ≤ N`, twice independently), produced the first kernel inhabitant of a
> family-17 class (1 of 72) and the first kernel evaluations of `staircaseNetX` (two points, on
> an `m = 2` highway outside the open corridor), showed five Front-B dispatch names to
> collapse onto one proposition (one pair by `Iff.rfl`, one link still by docstring only) and a
> sixth Front-C route equivalent to its own open problem — leaving one open obligation, two
> bare `def : Prop` period-24 statements, one unstatable `C^L` bound, 71 evidence-tier classes,
> and a GPU campaign whose six `\SAT`-grade box-relative verdicts are unchanged because its
> newest file has not moved since `2026-12-09 23:01`.**

**End of delta 1.** Rounds ≤ 28 only. Every number above is a byte measurement; every
disagreement with the round-28 brief is listed in §6 rather than silently resolved; every
sentence that could not be checked against a byte is in §7 with the artifact that would settle
it. This file should be re-read when `[S93]`/`[S94]` are re-gated (U9) and when the three
`[?]` summaries are re-run through `[GATE28]` (U4).
