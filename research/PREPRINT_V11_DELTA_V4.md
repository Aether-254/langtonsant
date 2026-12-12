# Preprint v11 — Appendix R, delta 4: round 31 absorbed

**Lane:** F10, round 32 (paper / delta). **Owned file:** this one, created. No other file was
touched, renamed, edited or run.
**Snapshot:** `2026-12-10 10:54 +08:00`, checkout `release/v0.1-2026-12-08`, HEAD `01d3b44`.
**Predecessor:** `research/PREPRINT_V11_DELTA_V3.md`, which absorbed round 30. This file absorbs
round 31 into the same skeleton and does not re-open delta 3's findings.

**What this document is.** Ten round-31 rows — **seven gated `.lean` modules**, **one round-29
module installed during round 31**, and **two audit/evidence tools** — each with a pair: what the
row **licenses** as paper prose and what it **does not license**. Round 31 is the round in which
Front A stopped being a list of counts and acquired a *structural* theorem (an exact match
criterion plus a universal upper bound), and the round in which a Lead-written step law was
**refuted in the kernel** for the second round running (`-2/0` for the port voltage, after `43` at
`L = 6` in round 30). The `DOES-NOT-LICENSE` column therefore still carries weight.

**What it is not.** Not a release. Not a claim that any front is closed. Not a claim that any
`def : Prop` is proved. Not a claim that any family of Case I is proved — family 18 is a **prefix**
and is marked so in every row that mentions it. Not a re-grade of rounds ≤ 30 beyond what a
round-31 byte says. **No `.lean` file was compiled, built, edited or run for this document; no
`lake build`; no `SingleBlackEarly`/`SingleBlackFull`; no gate tool and no census script was
executed.** Every number below is read from a `.lean` byte, a `.summary`, a `.lean.log`, a tool
report, or recomputed by `grep -c`/`wc -l`/`md5sum`/`stat` over those artifacts. I ran **no** Lean,
**no** gate tool, **no** census script and **no** `lake` command. The shell verbs used were
`md5sum`, `wc -l`, `stat -c`, `grep`, `sed`/`awk` for line-addressing, `ls`, `find`, `git` and one
short `python3` pipe-count check of this file's own tables — nothing that executes a `.lean` byte.

---

## 0. Reading guide

### 0.1 Scope tags (inherited, unchanged since delta 1 §0.1)

`[K]` kernel theorem · `[K0]` kernel, axiom-free · `[KD]` kernel whose content is a finite
`decide` · `[O]` open `def … : Prop` · `[E]` external computation, outside the kernel ·
`[?]` self-reported verdict with no archived log · `[N]` **no artifact**.

**`def : Prop` is never counted as a theorem**, and the counting pattern stays the arity-aware one
adopted in delta 2 §0.1:

```
^\s*(noncomputable )?def +\w+.*: *Prop
```

Round 31 has **seven** such rows across the eight modules, six of which are declared obligations
(§4.1) and one of which (`a298_MatchAtUniform`) is a predicate *definition*, not an obligation.
`private` declarations: **0** in all eight modules.

### 0.2 Citation key — the eight round-31 modules

| key | path | md5 (8) | lines | bytes | thm | prints | `def:Prop` | `[]` rows | `choice` rows |
| :--- | :--- | :--- | ---: | ---: | ---: | :-: | :-: | :-: | :-: |
| `[S106]` | `scratch-codex/persist-b/S106CandidateGeomParityResidueTwo.lean` | `47f2709c` | 220 | 9,566 | 12 | 12 | 1 | 3 | 0 |
| `[S107]` | `scratch-codex/persist-b/S107LayerTablePeriodMinimal.lean` | `75d2afc3` | 157 | 7,062 | 8 | 8 | 0 | 4 | 0 |
| `[A298]` | `scratch-codex/persist-a-width/A298CutFreeMatchCriterion.lean` | `eb7b0785` | 330 | 15,150 | 15 | 15 | 1 | 3 | **3** |
| `[A299]` | `scratch-codex/persist-a-width/A299CutFreeThreeQuarterBound.lean` | `e091e4fc` | 352 | 15,445 | 18 | 18 | 0 | 1 | 0 |
| `[BP145]` | `scratch-codex/persist-bprime/BP145PortVoltageSlackBound.lean` | `11eebb38` | 287 | 12,396 | 10 | 10 | 0 | 3 | 0 |
| `[R141]` | `scratch-codex/persist-c/Round141RankUsedPerWordThreshold.lean` | `81d05e32` | 296 | 13,177 | 10 | 10 | 1 | 5 | 0 |
| `[CI95]` | `scratch-codex/persist-d/CaseI95EighteenthFamilyPrefix.lean` | `9534d5db` | 891 | 49,382 | 35 | 35 | **3** | 3 | **18** |
| `[R139]` | `scratch-codex/persist-c/Round139RankOneRungNine.lean` | `dee51915` | 856 | 33,535 | 63 | 63 | 1 | 1 † | 15 † |
| **Σ** | — | — | 3,389 | 155,713 | **171** | **171** | **7** | **23** | **36** |

Counts are mine, taken as delta 3 §3(d) requires: `thm` = `grep -cE '^(private |protected )?
(theorem|lemma) '`, `prints` = `grep -c '^#print axioms'`, `[]` = `grep -c 'does not depend on any
axioms'` over the module's archived `.lean.log`, `choice` = `grep -c 'Classical.choice'` over the
same log, `lines`/`bytes` = `wc -l`/`stat -c%s`, `md5` = `md5sum`. Every md5 matches the md5 its
own `.summary` records; `md5 stable: yes` / `before == after` in all eight.

**† `[R139]` is the one row whose axiom partition is attested, not recountable**: there is **no
`.lean.log`** for it in the round-31 archive (§0.3), only a 14-line `.summary` that prints
`targets=63`, `zero_axiom=1`, `CHOICE_ROWS=15`, `AXIOM_SETS=[propext] (32 chunk decide leaves) /
[propext, Classical.choice, Quot.sound] (symbolic) / none (witness)`. So its `[]` and `choice`
cells are a **quotation of a claim**, tagged `[?]` in §2, and the Σ row's `[]`=23 and `choice`=36
inherit that tag on two of their columns.

Axiom sets, exactly as printed:

| key | `[]` | `[propext]` | `[propext, Quot.sound]` | `[propext, Classical.choice, Quot.sound]` | Σ |
| :--- | :-: | :-: | :-: | :-: | :-: |
| `[S106]` | 3 | 3 | 6 | 0 | 12 |
| `[S107]` | 4 | 0 | 4 | 0 | 8 |
| `[A298]` | 3 | 3 | 6 | 3 | 15 |
| `[A299]` | 1 | 5 | 12 | 0 | 18 |
| `[BP145]` | 3 | 1 | 6 | 0 | 10 |
| `[R141]` | 5 | 2 | 3 | 0 | 10 |
| `[CI95]` | 3 | 3 | 11 | 18 | 35 |
| `[R139]` | † | † | † | † | 63 |

**No round-31 module declares an axiom** (`grep -c '^axiom '` = 0 in all eight), none uses
`native_decide` outside header prose, and the only `Classical.choice` is Lean core's, reached
through `omega` over `Int`/`Nat` (`[CI95]`, 18 rows) and through `Vector.ofFn` lemmas (`[A298]`,
3 rows) and the Round-62 symbolic baseline (`[R139]`, 15 rows). `[A299]`'s own axiom table in its
lane `.summary` is **wrong in the optimistic direction** — it lists ~13 rows as `[]` where the log
prints `[]` once, `[propext]` five times, `[propext, Quot.sound]` twelve times. The Lead's gate
record caught this; this document uses the **log**, not the lane's table (§1 L5).

### 0.3 The round-31 gate archive, and the three things wrong with it

The archive is `research/gate-logs-2026-12-10-round30/` — **still named `round30`** although it
now holds round 31. It contains **16** `.summary` files: six round-30 records (`A297`, `BP144`,
`S103`×2, `S104`, `Round140`), **ten** round-31 records (eight with `ROUND=31`: `A298`, `A299`,
`BP145`, `CaseI95`, `F9_fam_census_round31`, `Round141`, `S106`, `S107`; one `ROUND=29` installed
during round 31: `Round139`; one Lead note without a `ROUND=` field:
`Round141_independent_python_check`), plus `SUMMARY.md`, the round-30 `LEAD_RUN`/`LEAD_GATE`
pair, and three independent Python checks (`A297_…py`, `Round139_…py`, `Round141_…py`).

Three defects, all citable:

1. **The directory name no longer describes its contents.** A reader who looks for round-31 gate
   logs by name finds round 30's. Same class as round 30's six fabricated filenames (delta 3
   §3b) and as `Round140…summary:7`'s `lines: 309` (delta 3 §3c): the artifact's *label* drifted,
   the bytes did not.
2. **The machine-readable verdict key was still not adopted.** `grep -l 'GATE_VERDICT' *.summary`
   over all 16 files returns **nothing**; `grep -c 'MODULE_VERDICT'` returns **0 on every file**.
   Delta 3 §3(a) wrote the rule ("emit `MODULE_VERDICT=` per module and mirror it in the
   `.summary`"), round 31 did not follow it, so every verdict in this round is free text
   (`VERDICT=PASS`, `VERDICT: PASS -- and it CORRECTS THE LEAD'S BRIEF`, …) and **no cross-round
   count is greppable**. Nine of the ten round-31 records do carry `GATE_TOOL=manual-by-lead`
   (the tenth is the Lead's Python-check note, which is not a gate); that part of delta 3 §0.3 is
   *held*.
3. **`[R139]` has no archived `.lean.log`** while the other seven do. Its per-theorem axiom claims
   are therefore a 14-line attestation. This is delta 3 §3(d)'s exact warning ("`zero-axiom` is a
   `grep`, not a recollection") applied to the one file where the `grep` cannot be run.

### 0.4 Tools, reports and the two evidence artifacts

| key | path | md5 (8) | lines | bytes | tier |
| :--- | :--- | :--- | ---: | ---: | :--- |
| `[GATE31]` | `scripts/gate_round31.py` | `d6d4926f` | 1,280 | 53,808 | tool |
| `[GATE31DOC]` | `research/GATE_TOOL_ROUND31.md` | `68549f23` | 540 | 30,062 | tool report |
| `[F9C31]` | `scripts/fam_census_round31.py` | `1b604fd5` | 1,692 | 75,957 | `[E]` |
| `[F9-31]` | `research/F9_ROUND31.md` | `9ab042ac` | 483 | 23,954 | `[E]` |
| `[R141PY]` | `research/gate-logs-2026-12-10-round30/Round141_independent_python_check.py` | — | 37 | — | `[E]` |
| `[R139PY]` | `research/gate-logs-2026-12-10-round30/Round139_independent_python_check.py` | — | 46 | — | `[E]` |
| `[A297PY]` | `research/gate-logs-2026-12-10-round30/A297_independent_python_check.py` | `53454667` | 48 | 1,436 | `[E]` |

`[GATE31]`'s manifest is **the five round-30 modules** (`A297`, `BP144`, `S103`, `S104`,
`Round140`) and its `--all` run prints `AGGREGATE_PARTITION: all_pass=5 partial=0 rejected=0
failed=0 missing=0`, `ALL_PASS=5/5`, `GATE_VERDICT=ALL_PASS`, exit 0, with
`INPUT_SNAPSHOT_MD5=7bf418202686b1d64a223e4eb72f55a5`. **None of round 31's eight modules is in
that manifest** — so `ALL_PASS=5/5` is a statement about round **30**, and this delta's §2 row
L10 says so rather than borrowing the tool's authority for round 31.

---

## 1. LEAD-PROSE-CORRECTIONS（散文纠错表，round 31）

Five rows where round-31 prose and the bytes disagree. The bytes win. **F10-4** marks rows found
while writing this file.

| # | 原句 (as written) | 错在哪 | 更正 | 谁发现的 |
| :-: | :--- | :--- | :--- | :--- |
| L1 | the commissioned width-2 condition was formalised as **`¬(w0↔w2) ∨ ¬(w1↔w3)`** (round-31 P3 brief to the `[A298]` lane) | it is **not the necessary condition and it is not equivalent to one**. The kernel proves the *other* disjunction, `(w[0]=true ↔ w[2]=true) ∨ (w[1]=true ↔ w[3]=true)` (`a298_k2_necessary`, `:224`, `[propext, Classical.choice, Quot.sound]`). The commissioned form is **refuted** by a cut-free word at `L = 6`: the all-`false` word satisfies both equalities, so both negations are false, and that word is kernel-certified cut-free (`[A297]` `a297_cutFree_witness_L6`) | a **LEAD-PROSE-CORRECTION header, not a theorem**: the correct necessary condition is the OR of the two equalities, equivalently "the two split configurations `b0+b2 = 1` and `b1+b3 = 1` cannot both occur"; the commissioned `¬(…) ∨ ¬(…)` must not be quoted from any brief. (The `[A298]` lane summary names the all-`white` word as the refuting instance; either word works, and the `false` one carries a kernel certificate) | P3 lane; Lead re-checked; re-confirmed **F10-4** |
| L2 | "`48 · 4 = 192 = 3 · 2^6`, so the 3/4 upper bound is attained **exactly at `L = 6`**" (`[A299]`'s docstring on `a299_L6_attains_three_quarters`, `:315`) | "exactly" is unsupported and is contradicted by the round-31 Lead enumeration: the bound is **attained for `L = 4, 5, 6, 7`** (`12·4 = 48 = 3·2^4`, `24·4 = 96 = 3·2^5`, `48·4 = 192 = 3·2^6`, `96·4 = 384 = 3·2^7`) and **strictly beaten from `L = 8`**. The file's *own* mechanism sentence gives this away: `ev.length = 3 < 4` at `L = 6` is an instance of `⌊L/2⌋ < 4`, which holds for **every** `L ≤ 7`, not for `L = 6` alone | quote the two kernel instances `L = 6` (=) and `L = 8` (<) and nothing more; the `L ≤ 7` uniformity is a **named, easy, unwritten obligation** (§4.3 A300) whose evidence is `[E]`, not kernel | **F10-4** |
| L3 | `VERDICT=PASS` on `[S106]`, `[A298]`, `[R141]`, `[R139]`, `[CI95]` (round-31 hand gate, five summaries) | `[GATE31]`'s own severity rule maps **"the source contains a `def … : Prop`"** to `PASS_PARTIAL`, and these five modules declare **7** such rows between them (§0.2, §4.1). So the two verdict vocabularies in this campaign disagree on five of eight lanes — neither is wrong about the mathematics, and the tool has not been run on these bytes | any paper sentence quoting `PASS` for those five must carry the qualifier "(hand gate; the `def : Prop` rows are declared obligations, so the audit tool's lattice would say `PASS_PARTIAL`)". `[S107]`, `[A299]`, `[BP145]` declare **0** `def:Prop` and are unambiguous | **F10-4** |
| L4 | "`printed=18/18` … only `[]`, `[propext]`, or `[propext, Quot.sound]`" plus a table listing ~13 rows as `[]` (`[A299]` lane `.summary`) | the log prints **one** `[]` (`a299_toList_length`), **five** `[propext]`, **twelve** `[propext, Quot.sound]`. The lane's *counts* are right (18/18) and its *sets* are optimistic. `[A298]`'s table, by contrast, matches its log row for row | for this file the **log** is authoritative, as in delta 3 §3(d): report `[]`×1 and never quote a lane-authored axiom table without recounting it | Lead's `[A299]` gate record; reapplied **F10-4** |
| L5 | `[F9C31]`'s own lane report: "`CaseI95` … 892" lines, and "no `rUsedUpTo` token" for the Round141 cross-check | `wc -l` on `[CI95]` is **891**; and the cross-check was skipped because the lane searched the names `B141`/`BP141` while the file that carries `rUsedUpTo` is `Round141RankUsedPerWordThreshold.lean`. Both are **self-disclosed** in the same summary, which is the good outcome — but the round still shipped a check that was not performed until the Lead performed it | `[F9C31]`'s line counts are re-derived here; the Round141 cross-check exists and is `[R141PY]`'s, not `[F9C31]`'s. Delta 3 §3(b) generalised ("never complete a selector from a prefix"): this is the same defect with a *name* prefix instead of a path prefix | F9 lane, self-disclosed; requoted **F10-4** |

---

## 2. The round-31 delta: ten rows, ten `LICENSES` / `DOES-NOT-LICENSE` pairs

Rows L1–L7 are the seven gated `.lean` modules, L8 the round-29 module installed during round 31,
L9–L10 the two tools. Verbatim statements are quoted in §2.1 so a reader can check any cell.

| # | lane / key | module (md5·lines) | one-line theorem | axioms | **LICENSES** (what you may write) | **DOES-NOT-LICENSE** (what you may not) |
| :-: | :--- | :--- | :--- | :--- | :--- | :--- |
| L1 | P1 `[S106]` | `S106CandidateGeomParityResidueTwo` (`47f2709c`·220) | under `P % 4 = 2`, `candidateGeom P w = true` forces `s100_countTrue w P % 2 = 1` (`:136`) | `[K]`, `[]`×3, ⊆`{propext, Quot.sound}`, no `choice` | "the heading conjunct of the geometric candidate filter, under `P % 4 = 2`, is **equivalent** to odd popcount (`s106_heading_north_iff` `:116` + `s106_residue_two_forces_odd` `:126`), so a `candidateGeom`-passing word at this residue has odd popcount; this is the residue-2 counterpart of `[S103]`'s residue-0 even law, **re-derived from `S100` alone** (S103 is *not* imported); and the implication is **inhabited** — `(P, w) = (26, maskWord 1)`, popcount `1`, `candidateGeom = true` (`s106_residue_two_witness`, `:183`)" | "**sufficiency**" — `s106_open` (`:199`) states `odd popcount → candidateGeom = true` and is a **bare `Prop`, never asserted**; "odd popcount is the whole filter" (drift and phase stay positional); "`[S103]` is a dependency of this file" — it is a **second, independent proof** of the same bridge; "`survivorComplete 26`", "`¬ ConsistentWord 26 w`", "the `2^26` (or `2^24`) enumeration is now cheap" — a constant factor is removed, the exponential is not |
| L2 | P2 `[S107]` | `S107LayerTablePeriodMinimal` (`75d2afc3`·157) | the two-parameter heading layer table `(P, c) ↦ s100_dirOf (P + 2c)` has period `4` in `P` and `2` in `c`, **both minimal** (`:93`, `:101`, `:110`, `:117`) | `[K]`, `[]`×4, no `choice` | "the layer table is `4`-periodic in `P` and `2`-periodic in `c`, **neither period can be lowered** (`s107_layerTable_minimal_P` shifts `P` by `1` and changes the entry at `(0,0)`; `s107_layerTable_minimal_c` shifts `c` by `1` and changes the same entry; `s107_period_four_minimal` shifts `dirOf` by `2`), so any layer-table argument that assumes period `< 4` in `P` or period `1` in `c` is **wrong**; and the table is **complete on the 8 residue representatives**, `[north, south, east, west, south, north, west, east]` (`s107_layerTable_matrix`, `:136`), pinned to `(P % 4, c % 2)` by `s107_layerTable_residue` (`:124`)" | "**any count or parity law**" — this is a periodicity/minimality statement about a `Direction`-valued table and implies no statement about how many words pass anything; "the `c`-direction period is `1`" — explicitly the opposite (`2c` is *not* inert; `south ≠ north` at `(0,0)`); "period-`1` exclusion is a theorem about `dirOf`" — it is docstring prose, kernel-implicit only via `s107_layerTable_minimal_P`; "`4` is minimal because the only proper divisors of `4` are `1, 2`" is **divisor arithmetic in prose**, not a proved lemma |
| L3 | P3 `[A298]` | `A298CutFreeMatchCriterion` (`eb7b0785`·330) | under the `a296_toBlock` transport, `MatchAt k (p,p,p,p) ↔ ev.length = k ∧ od.length = k ∧ cnt ev = cnt od ∧ cnt ev + cnt od = k` (`:105`), and cut-freeness below `5` reduces to `k = 2` and `k = 4` only (`:279`) | `[K]`, `[]`×3, `choice`×3 (via `Vector.ofFn`, disclosed) | "the three counts `48 / 172 / 688` have a **structural** explanation, not a numerical one: the transport makes all four rows equal, so the four matching equations collapse to one symmetric condition (`a298_matchAt_uniform_iff`), odd widths can never match (`a298_matchAt_uniform_odd_impossible`, `:138`), `CutFreeBelow 5` becomes 'no uniform match at `k = 2` or `k = 4`' (`a298_cutFreeBelow_five_iff`), and the width-2 exclusion is the necessary condition recorded in §1 L1; `48` at `L = 6` is re-derived through `[A298]`'s **own** decision predicate, i.e. a second path" | "**any `∀` even-`L` density law**"; "any `C < 2` conclusion"; "the `43/64` plateau"; "the criterion is a closed form" — it is an exact **equivalence for this one uniform transport**, and a richer word→block map is untouched and unrefuted; "the second path is independent of `[A297]`" — both are still `decide` over `2^6 = 64` words, differing only in the predicate (the genuinely independent third path is `[A297PY]`'s from-scratch Python); "the commissioned `¬(…) ∨ ¬(…)` form is proved" — it is refuted (§1 L1) |
| L4 | P4 `[A299]` | `A299CutFreeThreeQuarterBound` (`e091e4fc`·352) | `∀ L ≥ 4, (a296_cutFreeList 5 L).length * 4 ≤ 3 * 2^L` (`:293`), with equality at `L = 6` (`:319`) and strict inequality at `L = 8` (`:326`) | `[K]`, `[]`×1, `[propext]`×5, `[propext, Quot.sound]`×12, no `choice` | "an **upper bound** with no enumeration: the two-xor quarter is exactly `2^(L-2)` words (`a299_k2_fraction`, `:233`, proved by an induction on `L`, not by listing `2^L`), and no cut-free word lies in it, so `4·(a296_cutFreeList 5 L).length ≤ 3·2^L` for **every** `L ≥ 4`; the bound is **tight at `L = 6`** (`a299_L6_attains_three_quarters`) and **strict at `L = 8`** (`172·4 = 688 < 768`)" | "**any `∀` even-`L` law**" — the file's own docstring says the `L ≥ 8` plateau stays an `[A297]` measurement; "the `43/64` plateau"; "attained exactly at `L = 6`" — **false per §1 L2** (`L = 4,5,7` attain it too, `[E]`); "density equals `3/4`" — the theorem is `≤`; "`L = 6` is special because the width-4 condition is vacuous" — that reasoning covers all `L ≤ 7`; "any `C < 2` counting law" |
| L5 | P5 `[BP145]` | `BP145PortVoltageSlackBound` (`11eebb38`·287) | `(bp143_Q w N).natAbs ≤ N` (`:116`), `N − (bp143_Q w N).natAbs = 2·min p (N−p)` (`:136`), and `Q (N+1) = Q N + (if w N then −1 else +1)` (`:222`) | `[K]`, `[]`×3, no `choice` | "the port voltage is bounded by the horizon (`(bp143_Q w N).natAbs ≤ N`), its distance to the nearer extreme is **exactly** `2·min(p, N−p)`, hence off the two extremes the slack is at least `2` (`:193`), and the one-step law is `±1` with the sign forced by the direction — **and the brief's requested `−2/0` form is refuted as a theorem** (`bp145_Q_step_requested_form_false`, `:232`, witness: the all-white word at `N = 1`); non-vacuity at both extremes and in the middle (`:247`, `:256`, `:265`, all `[]`)" | "**any revival of Front B′**" — the slack is a re-encoding of the popcount, so B′ stays retired *harder*; "any `o(N)` port-voltage bound"; "any `tailVoltageSlack` / midpoint / highway consequence"; "the `−2/0` step law" — refuted, not merely unproved; "the `natAbs` bound `(bp143_Q w N).natAbs ≤ N` is evidence of bounded drift" — it follows from `Q = N − 2p` and `0 ≤ p ≤ N` and says nothing about the ant's position |
| L6 | P6 `[R141]` | `Round141RankUsedPerWordThreshold` (`81d05e32`·296) | per-word thresholds `rUsedUpTo w (T−1) = 3 ∧ rUsedUpTo w T = 4` for `T = 15,16,23,16` (`:132`,`:139`,`:146`,`:153`), and `rUsedUpTo s (N+1) = rUsedUpTo s N ∨ = rUsedUpTo s N + 1` for **every** state (`:213`) | `[K]`, `[]`×5, no `choice` | "over the four-word Front-C dictionary the rank leaves `≤ 3` at `T(blank) = 15`, `T(sb) = 16`, `T(tb) = 23`, `T(tbd) = 16`, certified at two points each by `decide` with **zero** axioms; and — the one genuinely symbolic item — **`rUsedUpTo` is `1`-Lipschitz in `N` for every state**, by `rUsedUpTo = qUsed` and a `List.range_succ`/`countP_append` counting argument, with `r141_nondecreasing` as corollary; the table is cross-checked by a `decide` path and a per-row symbolic path (`:196`)" | "**any threshold for a word outside the four**" — the file says so at `:235`–`:243`; "`r141_all_states_open`" — it is a bare `Prop` (`:244`) and is **known FALSE** (`blank` reaches `4` at `N = 15`); "the campaign's `rUsedUpTo ≤ 3` obligation is discharged"; "`T` is *the first* horizon with value `4`" — what is proved is the **two-point pair**; firstness is a two-line corollary of `r141_nondecreasing` and the pair, and is **not written** (§4.3); "`10` independent statements" — `r141_threshold_table_cross` is a conjunction of two of the others and `r141_threshold_master` is a conjunction of eight, so `10` printed rows carry **8** statements, one of which (`r141_nondecreasing`) is a corollary of another |
| L7 | P7 `[CI95]` | `CaseI95EighteenthFamilyPrefix` (`9534d5db`·891) | twelve single-step run-reduction lemmas `case95_{E,W,N,S}_b1_r{j}` on the eighteenth family (`(a,b) = (10t−1, 9t−1)`, `q = 8`), each `phi95 t (succPQ …).1 = addPoint (phi95 t L) (u34 (turn c d))` under `4 ≤ t`, band `k = 1`, one offset range (`:298`–`:816`) | `[K]`, `[]`×3, `choice`×18, **3 bare Props** | "family 18's **prefix layer** exists and is kernel-checked: `20` potential/band bricks (`X95_low`, `X95_r1…r5`, `c95_low`, `c95_r1…r5`, `k95_r0…r3`, `m95_nonneg`/`m95_le`/`m95_even`, `phi95_reduce`), `12` class lemmas, and `pred95_clause_count = 12` which counts the declared clause lists (`:291`, `decide`, `[]`) — everything by `omega` on `Int` given the successor table; `18` of the `35` rows inherit `Classical.choice` from `omega` over `Int`, disclosed" | "**family 18 is proved**" — it is not, and every header in the file says `族 18 未证明，禁止计入族账`; "the reachable-state table is complete" — the file says `COUNTING, NOT completeness`; "`a family-18 class needs t = 5`" — `[F9C31]`'s `FAM18_TMIN=5` is `[E]` and the 12 landed clauses are band-1 only and **never empty** (measured), so this is an extrapolation; "the three assembly obligations are discharged" — `caseI95_step_open` (`:819`), `caseI95_no_drift_open` (`:830`), `caseI95_q8_full_linear_excess_open` (`:841`) are **bare `Prop`s, never asserted**; "`35` independent theorems" — `a95_spec`/`b95_spec` (`:851`, `:852`) are `rfl` restatements of the definitions |
| L8 | P6 (round 29, installed round 31) `[R139]` | `Round139RankOneRungNine` (`dee51915`·856) | at `N = 9` the corridor cell is **empty**: `rUsedUpTo s 9 ≤ 1 → revisitCount s 9 ≤ 1` (`:698`), hence any rank-1 counterexample has `10 ≤ N` (`:727`) | `[K]` (63 prints), `[?]` axiom partition (§0.2 †) | "the `N = 9` cell of the rank-1 corridor is **empty**, by an exhaustive check over all `4 × 512` colour sequences that is *justified* rather than materialised: trajectory determinism (`pdEnd_colorSeqN`), the count bridges `VofL_eq_VupTo`/`EofL_eq_EupTo`, and `mem_allLists` + `realizable_of_state`; hence the corridor is now `rUsedUpTo = 1 ∧ 2 ≤ revisitCount ∧ 10 ≤ N` (`:740`), one rung sharper than `[R138]`'s `9 ≤ N`, and the hypothesis is **inhabited** at `N = 9` by `twoBlack` (`:765`), so emptiness is not vacuous" | "**the global unicyclic-revisit statement**" — `r139_unicyclic_revisit_le_one_open` (`:757`) is a bare `Prop`, never asserted; "the corridor is inhabited" — it is not, by this lane or any other; "the corridor is empty for all `N`" — that is exactly the bare `Prop`; "no counterexample up to `N = 32`" is **header prose**, not a theorem, and not recomputed here; "`[R139]`'s axiom rows were audited" — there is **no `.lean.log`** (§0.3 defect 3) |
| L9 | F8 `[GATE31]` | `scripts/gate_round31.py` + `[GATE31DOC]` (`d6d4926f`·1,280) | an independently recomputable audit of the **round-30** hand gate: 47 self-test controls, then a byte-level recount of `printed`/`targets`/`sorryAx`/static-scan/`def:Prop`/`md5` for the five round-30 modules | tool, not a proof | "the round-30 hand gate reproduces: `ALL_PASS=5/5`, `AGGREGATE_PARTITION: all_pass=5 partial=0 rejected=0 failed=0 missing=0`, `GATE_VERDICT=ALL_PASS`, exit 0; the manifest is five `(module, path)` pairs copied from each `.summary`'s `module:` field and md5-corroborated, and it is self-tested for existence; the comment-stripper is validated in **both** directions (`15` raw header-prose hits on the round-30 five → `0` after stripping, and a string literal does not shield a real `sorry`); `def : Prop` detection is structural and pinned to three real repository lines" | "**anything about round 31**" — none of the eight round-31 modules is in the manifest, so `ALL_PASS=5/5` is not evidence for them; "the mathematics was verified" — `PASS` here means *the log matches the source at this md5 with one axiom row per target and no `sorryAx`*, nothing more; "`PASS` means the theorem is not definitional" — `PASS_PARTIAL` is the tool's own `def:Prop` trigger and it cannot see a `unfold; rw` headline (delta 3 §3e, unchanged) |
| L10 | F9 `[F9C31]` | `scripts/fam_census_round31.py` + `[F9-31]` (`1b604fd5`·1,692) | an exact-integer census of the family-17 `m86` empty window and of family 18's `m95`, `57/57` assertions (`47` positive, `10` negative/control), self-declared `Nothing here enters the Lean trust base` | `[E]` — **evidence, no kernel** | "on the family domain `t ≥ 4`, `{t : m86 t = 0} = {4}` and `{t : m95 t = 0} = {4}`; **`71 of 72`** family-17 classes *mention* the `m86` window and exactly **2** become unsatisfiable at `t = 4` (`N/b3/#18`, `W/b2/#16`) — the two classes that now have kernel `∃` (`[CI93]`, `[CI94]`); the fourth independent path reproduces `(5,123,true) → (79,.west)`, `(5,79,false) → (118,.north)`, `cap86 5 = 124`; and the mutants have teeth (`m86 −2 → −3` kills the zero set; `cap86 +1` breaks the derived identity at `197/197`)" | "**any of it as a theorem**" — self-declared `[E]`; "`m86 t = 0 ⟺ t = 4`" over all of `ℤ` — **false**, `m86 3 = 0` too, which is why every family-17 lemma carries `4 ≤ t` and why that hypothesis is **load-bearing**; "`FAM18_TMIN=5` is a census result for family 18" — it holds for the *full* table, and the 12 published clauses are band-1 only and never empty; "the Round141 cross-check was done here" — it was not (§1 L5) |

**The one thing the round changes about the campaign's shape.** Round 31 converts Front A from
*three measured numbers* to *one criterion plus one universal bound*, converts Front B's parity
measurement into a **two-residue** theorem (even at `P % 4 = 0`, odd at `P % 4 = 2`), pins the
heading layer to a **minimal 8-entry table**, closes Front B′ **quantitatively** while refuting a
Lead-written step law in the kernel, adds one genuinely **symbolic** structural fact on Front C
(`0`-or-`+1` for all states) and installs round 29's `N = 9` rung — while proving **no family**,
deciding **no** census obligation, and leaving both the `2^24` enumeration and the `C < 2` counting
question exactly where they were.

### 2.1 Verbatim statements (signature lines, so every cell above is checkable)

```
[S106]  s106_candidateGeom_popcount_odd (P) (w) (hP : P % 4 = 2) (h : S87.candidateGeom P w = true)
          : s100_countTrue w P % 2 = 1                                            -- :136
        s106_residue_two_forces_odd (P c) (hP : P % 4 = 2) (h : (P + 2*c) % 4 = 0)
          : c % 2 = 1                                                             -- :126
        s106_heading_north_iff (P) (w)
          : (wordTrace w P).2 = .north ↔ (P + 2 * s100_countTrue w P) % 4 = 0      -- :116
        def s106_open : Prop := ∀ P w, P % 4 = 2 → countTrue w P % 2 = 1
                                 → S87.candidateGeom P w = true                   -- :199, BARE

[S107]  def s107_layerTable (P c : Nat) : Direction := s100_dirOf (P + 2 * c)          -- :90
        s107_layerTable_period_P (P c) : s107_layerTable (P + 4) c = s107_layerTable P c   -- :93
        s107_layerTable_period_c (P c) : s107_layerTable P (c + 2) = s107_layerTable P c   -- :101
        s107_layerTable_minimal_P : ∃ P c, s107_layerTable (P + 1) c ≠ s107_layerTable P c -- :110
        s107_layerTable_minimal_c : ∃ P c, s107_layerTable P (c + 1) ≠ s107_layerTable P c -- :117
        s107_layerTable_residue (P c) : s107_layerTable P c = s107_layerTable (P % 4) (c % 2) -- :124
        s107_layerTable_matrix :
          [ … 8 entries … ] = [.north, .south, .east, .west, .south, .north, .west, .east]  -- :136

[A298]  a298_matchAt_uniform_iff (p) (k) :
          A219.MatchAt (k : Int) p p p p ↔ p.ev.length = k ∧ p.od.length = k ∧
            A219.cnt p.ev = A219.cnt p.od ∧ A219.cnt p.ev + A219.cnt p.od = k      -- :105
        a298_matchAt_uniform_odd_impossible (p) (k) (hk : k = 2*m+1)
          : ¬ A219.MatchAt (k : Int) p p p p                                      -- :138
        a298_cutFreeBelow_five_iff (w)
          : a296_cutFreeBelowDec 5 w = true ↔ a298_cutFreeBelow5Dec w = true       -- :279
        a298_k2_necessary (w) (hL : 4 ≤ L) (h : a296_cutFreeBelowDec 5 w = true)
          : (w[0] = true ↔ w[2] = true) ∨ (w[1] = true ↔ w[3] = true)              -- :224
        a298_L6_all_constraints : (a296_cutFreeList 5 6).length = 48               -- :300

[A299]  a299_k2_fraction (L) (hL : 4 ≤ L) : (a296_allWords L).countP a299_two_xor_dec = 2^(L-2)  -- :233
        a299_cutFree_upper_bound (L) (hL : 4 ≤ L)
          : (a296_cutFreeList 5 L).length * 4 ≤ 3 * 2^L                            -- :293
        a299_L6_attains_three_quarters : (a296_cutFreeList 5 6).length * 4 = 3 * 2^6          -- :319
        a299_L8_strictly_below_three_quarters : (a296_cutFreeList 5 8).length * 4 < 3 * 2^8   -- :326

[BP145] bp145_Q_abs_le (w) (N) : (bp143_Q w N).natAbs ≤ N                             -- :116
        bp145_Q_slack (w) (N) :
          N - (bp143_Q w N).natAbs = 2 * min (bp144_popcount w N) (N - bp144_popcount w N)  -- :136
        bp145_Q_slack_ge_two_off_extreme (w) (N) :
          bp143_Q w N ≠ N → bp143_Q w N ≠ -N → N - (bp143_Q w N).natAbs ≥ 2        -- :193
        bp145_Q_step (w) (N) :
          bp143_Q w (N + 1) = bp143_Q w N + (if w N then -1 else 1)                -- :222
        bp145_Q_step_requested_form_false :
          ¬ ∀ w N, bp143_Q w (N+1) = bp143_Q w N + (if w N then -2 else 0)         -- :232

[R141]  abbrev T_blank := 15  abbrev T_sb := 16  abbrev T_tb := 23  abbrev T_tbd := 16  -- :112–:124
        r141_threshold_blank : rUsedUpTo blank (T_blank - 1) = 3 ∧ rUsedUpTo blank T_blank = 4  -- :132
        r141_monotone_step (s) (N) :
          rUsedUpTo s (N+1) = rUsedUpTo s N ∨ rUsedUpTo s (N+1) = rUsedUpTo s N + 1    -- :213
        r141_nondecreasing (s) (N) : rUsedUpTo s N ≤ rUsedUpTo s (N+1)            -- :229
        def r141_all_states_open : Prop := ∀ s N, rUsedUpTo s N ≤ 3               -- :244, BARE, FALSE

[CI95]  def a95 t := 10*t - 1   def b95 t := 9*t - 1   def m95 t := 2*((t-1)/2) - 2   -- :61–:63
        case95_E_b1_r1 {t L} {c} (ht : 4 ≤ t) (hk : k95 t L = 1) (h1) (h2) :
          phi95 t (succPQ (a95 t) (b95 t) (L, .east) c).1 =
            addPoint (phi95 t L) (u34 (turn c .east))                             -- :298
        pred95_clause_count :
          eastClauseCount95 + northClauseCount95 + westClauseCount95 + southClauseCount95 = 12  -- :291
        def caseI95_step_open : Prop := …                                         -- :819, BARE
        def caseI95_no_drift_open : Prop := …                                     -- :830, BARE
        def caseI95_q8_full_linear_excess_open : Prop := …                        -- :841, BARE

[R139]  r139_N9_cell_empty (s) : rUsedUpTo s 9 ≤ 1 → revisitCount s 9 ≤ 1               -- :698
        r139_counterexample_N_ge_ten (s) (N) (u v) : ¬ undMult s N u v ≤ 2 → rUsedUpTo s N ≤ 1 → 10 ≤ N  -- :727
        r139_corridor_exact_shape (s) (N) (u v) : … → rUsedUpTo s N = 1 ∧ 2 ≤ revisitCount s N ∧ 10 ≤ N  -- :740
        tb_N9_rank_one_witness : rUsedUpTo tbBoard 9 = 1 ∧ revisitCount tbBoard 9 = 1    -- :765
        def r139_unicyclic_revisit_le_one_open : Prop :=
          ∀ (s : State) (N : Nat), rUsedUpTo s N = 1 → revisitCount s N ≤ 1       -- :757, BARE
```

Two facts about `[R141]` that the table's `LICENSES` cell does not spell out, because they are
*derivable and unwritten*: (i) firstness of each `T` follows in two lines from
`r141_nondecreasing` plus the endpoint pair (`N ≤ T−1 → rUsedUpTo s N ≤ 3`), and is **not stated**;
(ii) `T(tb) = 23` is the only threshold that differs materially from the `(14,3)` window's edge,
and it is `[R141PY]`'s independent simulation — not the kernel — that confirms
`blank N = 12..15 → 2,3,3,4` and all four `T` values (`[E]`).

---

## 3. WHAT ROUND 31 ADDS

1. **The parity law becomes two-sided on the even residues, and the second side is independent.**
   `[S103]` (round 30) proved `P % 4 = 0 ∧ candidateGeom → popcount even`; `[S106]` proves
   `P % 4 = 2 ∧ candidateGeom → popcount odd` from `S100` alone, **without importing `S103`**. Read
   together with the heading bridge, this says the heading conjunct of the candidate filter is
   *equivalent* to the popcount parity determined by `P`, which is why S101's 1,444/1,444
   measurement had to come out the way it did. Inhabited, not vacuous: `(26, maskWord 1)`.

2. **Front A acquires a reason, and the reason is quantitative.** `[A298]`'s criterion makes the
   three counts `48 / 172 / 688` consequences of one symmetric matching condition under one fixed
   transport, and `[A299]` turns that into a **universal** statement: `4·|cutFree L| ≤ 3·2^L` for
   every `L ≥ 4`, by a block count (`2^(L-2)`) and an induction, **not** by enumerating `2^L`
   words. `L = 6` attains the ceiling; `L = 8` does not. This is the first round in which the
   cut-free census of width 5 has *any* proved statement about infinitely many `L`.

3. **The heading layer is now a finite object with a proved minimal period.** `[S107]`: period `4`
   in `P`, `2` in `c`, both minimal, 8 residue rows, `[north, south, east, west, south, north,
   west, east]`. Any later argument that "period `2` in `P` is enough" or "`2c` is inert" is
   refuted in the kernel rather than by convention.

4. **Front B′ closes quantitatively and is retired harder, not revived.** `[BP145]`: `|Q| ≤ N`,
   slack exactly `2·min(p, N−p)`, `≥ 2` off the extremes, one-step `±1` — and the brief's `−2/0`
   form is a **refuted theorem**, with the all-white word at `N = 1` as witness. Combined with
   `[BP144]`'s mutual determination, `Q` is now known to carry exactly the popcount's information
   *and* to have no slack structure beyond it. No `o(N)` claim is made anywhere.

5. **Front C gains one symbolic fact and one installed rung — and no closure.** `[R141]`'s
   `0`-or-`+1` step law is proved for **every** state by a counting argument, not by enumeration;
   the four per-word thresholds are `decide` leaves with zero axioms; `[R139]`'s `N = 9` cell is
   empty and *inhabited at the hypothesis*, pushing the rank-1 corridor to `10 ≤ N` while leaving
   it un-inhabited. Family 18 gains a **prefix** (`12` class lemmas, `20` bricks) and remains
   **unproved**, with its three assembly obligations still bare `Prop`s.

---

## 4. OPEN / UNPROVED

### 4.1 Every bare `Prop` in the round-31 bytes (6 obligations + 1 predicate definition)

| # | declaration | file:line | content | status |
| :-: | :--- | :--- | :--- | :--- |
| O1 | `s106_open` | `[S106]`:199 | `∀ P w, P % 4 = 2 → countTrue w P odd → candidateGeom P w = true` | **OPEN**; never asserted, never refuted. Out-of-kernel probe: no zero-drift odd word at `P ∈ {2,6,10,14,18,22,26}` — `[E]`, one measurement, seven values |
| O2 | `r141_all_states_open` | `[R141]`:244 | `∀ s N, rUsedUpTo s N ≤ 3` | **KNOWN FALSE**, never asserted: `rUsedUpTo blank 15 = 4` (`r141_threshold_blank`). Listed so no reader mistakes the per-word thresholds for it |
| O3 | `r139_unicyclic_revisit_le_one_open` | `[R139]`:757 | `∀ s N, rUsedUpTo s N = 1 → revisitCount s N ≤ 1` | **OPEN**. If true the corridor is empty for all `N`; if false the sharp bound is the first inhabited `N ≥ 10`. Header prose asserts an exhaustive search to `N = 32` found none — **prose, not a theorem, not recomputed here** |
| O4 | `caseI95_step_open` | `[CI95]`:819 | the universal single-step closure for family 18 | **OPEN**. Only the 12 prefix classes are closed |
| O5 | `caseI95_no_drift_open` | `[CI95]`:830 | no drift at depth `cap95 t` | **OPEN** |
| O6 | `caseI95_q8_full_linear_excess_open` | `[CI95]`:841 | the sharp linear-excess bound for `q = 8` | **OPEN** |
| — | `a298_MatchAtUniform` | `[A298]`:66 | `A219.MatchAt (k : Int) p p p p` | **not an obligation** — a predicate definition. It is why `[A298]` carries `def:Prop=1` and why `[GATE31]`'s lattice would call the file `PASS_PARTIAL` (§1 L3) |

**Family 18 is not proved.** No row of this delta licenses "family 18", "a family-18 class", or
"the eighteenth family". `[CI95]`'s own headers repeat `族 18 未证明，禁止计入族账` at four places.

### 4.2 Every round-31 number that is a **measurement**, not a theorem

| measurement | where | tier | why it is not a theorem |
| :--- | :--- | :--- | :--- |
| cut-free counts `L = 4,5,7,9,11,12 → 12, 24, 96, 344, 1376, 2752` | `[A299]` gate summary, Lead's own enumeration this round | `[E]` | only `L = 6, 8, 10` have kernel theorems (`[A297]`:51, `:66`, `:74`); the other six points are a Python enumeration, corroborated *at* the three kernel points |
| the `43/64` plateau at `L = 8, 9, 10, 11, 12` | same | `[E]` | kernel content is `172` at `L = 8` and `688` at `L = 10` **only**; `43/64` is the reduced fraction of those two, and it is **not** a `∀` law, **not** a theorem for `L ≥ 8`, and **false at `L = 6`** (48/64). Round 30's correction stands; round 31 does not upgrade it |
| "the `3/4` bound is attained **iff** `L ≤ 7`" | `[A299]` gate summary | `[E]` + one-line mechanism (`⌊L/2⌋ < 4`) | the mechanism is genuinely one step from `a298_matchAt_uniform_iff`'s width hypothesis, but the uniform statement is **not written** (§4.3 A300) |
| `rUsedUpTo w N` for `N = 0..24`, four words | `[R141]`:32–:40 (header) | `[E]`/probe | the kernel pins two points per word, not the 25-row table; `[R141PY]` reproduces the four `T` values and `blank 12..15 → 2,3,3,4` independently |
| "`T w` is the **first** horizon with value `4`" | `[R141]` header + summary | derivable, **unwritten** | follows from `r141_nondecreasing` + the endpoint pair; not a stated theorem |
| no zero-drift odd word at `P ∈ {2,…,26}` | `[S106]`:42 and `:196` | `[E]` | seven values of `P`; says nothing about `O1` |
| `m86`/`m95` zero sets, `EMPTY_T={4}`, `FAM18_TMIN=5`, `71/72` mention the window, `2/72` empty at `t = 4`, mutant kills | `[F9C31]`, `[F9-31]` | `[E]` | self-declared: *"Nothing here enters the Lean trust base"*. `FAM18_TMIN=5` is about the **full** table; the 12 published clauses are band-1 only and never empty |
| "no corridor inhabitant up to `N = 32`" | `[R139]` header prose | unarchived `[E]` | prose in a docstring, no script in the archive |
| `ALL_PASS=5/5` | `[GATE31]` | tool, round **30** only | round 31's eight modules are outside its manifest (§0.4) |
| `--all` census `57/57` assertions | `[F9C31]` | `[E]` | assertions about a script, not about the ant |

### 4.3 Named, derivable, **and deliberately unwritten** (so no future round can claim them)

* **A300 `L ≤ 7 → equality`.** `a299_L6_attains_three_quarters` proves the instance `L = 6`;
  the uniform statement needs `a298`'s width hypothesis plus `⌊L/2⌋ < 4`. Round 31's own mechanism
  sentence (`ev.length = 3 < 4`) is an instance of it. Named in the `[A299]` gate record as an easy
  A300 obligation. Until written, `[A299]` licenses **two points and a bound**, nothing uniform.
* **The `prunePrefix` version of the parity law.** Still unwritten after round 30 (§7 U7 of the
  predecessor): `[S100]`:194 gives `prunePrefix P k w = headingConj && driftConj && phaseConj` by
  `rfl`, so both `[S103]`'s and `[S106]`'s theorems lift to `prunePrefix` by two
  `Bool.and_eq_true` steps. Neither module wrote it.
* **Odd `P` is vacuous, and the two residues combine.** If `P` is odd then `P + 2c` is odd, so
  `(P + 2c) % 4 ≠ 0` and `(wordTrace w P).2 ≠ .north` for **every** word — i.e. no word passes the
  heading conjunct at odd `P`. Combined with `[S103]` and `[S106]` this gives
  `c ≡ ⌊P/2⌋ (mod 2)` on even `P`. **Neither statement is a theorem in any file**; both are one
  step from `s106_heading_north_iff` / `s106_dirOf_north_iff`, and both must be derived, not cited.
* **Firstness of `T w`** (§4.2).
* **Period-`1` exclusion for `s100_dirOf`** — prose in `[S107]`, kernel-implicit via
  `s107_layerTable_minimal_P`.
* **`[CI95]`'s successor table completeness for `q = 8`** — the full BFS-verified table is cited in
  the file's own header as still missing; `pred95` is a **prefix** predicate over 12 clauses.

### 4.4 Unchanged by round 31 (carried from delta 3 §7, restated so the register stays complete)

`S87.survivorComplete 24 12`; `s93_no_consistent_word_24`; `¬ ConsistentWord 24 w`;
the `2^24` enumeration is still exponential (drift and phase stay positional — `[S103]` and
`[S106]` remove a constant factor, not the exponential); meet-in-the-middle still lacks a compact
representation of the half-word feasible set (`[S104]`'s split law is its *algebra*, not its
algorithm); the `C < 2` cut-free counting obligation (a richer word→block map is untouched and
unrefuted by `[A298]`/`[A299]`); the `rUsedUpTo ≤ 3` obligation in general form (inhabited only at
one four-word window and at the four per-word thresholds); the rank-1 corridor (empty at `N = 9`,
un-inhabited at `N ≥ 10`); family 17's assembly obligations `case91_step_open`, the drift bound and
the `q = 7` linear-excess bound, with `cap86` still BFS-derived evidence; and **every** family-18
obligation (§4.1 O4–O6).

Nothing in this document says a family is proved, a `∀` density law holds, a census row is a kernel
`∃`, or a `def : Prop` was discharged.

---

## 5. One licensed sentence for the abstract

> Round 31 adds five kernel-checked laws to the Langton's-ant corpus: the geometric candidate
> filter's heading test forces *odd* popcount at `P % 4 = 2` (the residue-0 even law of the
> previous round holding at `P % 4 = 0`), with the residue-2 implication inhabited at
> `(P, w) = (26, maskWord 1)`; the width-5 cut-free
> census obeys the universal bound `4·(a296_cutFreeList 5 L).length ≤ 3·2^L` for every `L ≥ 4`,
> with equality at `L = 6` and strict inequality at `L = 8`; the heading layer table
> `(P, c) ↦ dirOf(P + 2c)` has minimal period `4` in `P` and `2` in `c`, fixed by a complete
> eight-entry residue table; the port
> voltage satisfies `(bp143_Q w N).natAbs ≤ N` with slack exactly `2·min(p, N − p)` and the
> one-step law `Q(N+1) = Q(N) ± 1`; and `rUsedUpTo` increases by `0` or `1` per step for **every**
> state.

Every clause of that sentence is one of the ten rows above — the residue-`0` half of the first
clause is the previous round's `[S103]`, restated only so the pair reads as a pair — none of it is
`[E]`, and it contains no word about a family, a density law, or a proof of any `def : Prop`.
