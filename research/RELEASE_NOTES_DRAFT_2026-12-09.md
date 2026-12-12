# RELEASE NOTES — DRAFT (2026-12-09) — **NOT FOR PUBLICATION YET**

> ## `NOT PUBLISHED — draft only, awaiting Lead sign-off`
> This file is a **review draft**. No GitHub Release has been created, no git tag has been pushed, no Zenodo record
> has been updated or reserved, and no network call of any kind was made in producing it. Publishing remains blocked
> until **every** gate in §5 is closed. Nothing here may be copied into a release body, a Zenodo description or a
> README while any gate in §5 is open.

| | |
| :--- | :--- |
| **Target branch** | `release/v0.1-2026-12-08` (HEAD `01d3b44`, working tree carries expected untracked research artefacts only) |
| **Target channels** | GitHub Release on the above branch + Zenodo archive |
| **Zenodo Concept DOI** | `10.5281/zenodo.24973140` — auto-tracks the latest version |
| **Latest version DOI on record** | `10.5281/zenodo.24973141` (v0.1.1) |
| **Artifact root** | `artifact/frontiers-2026-12-08/` |
| **Draft author** | research sub-agent (pi lane), byte-audit only — **0 SAT solvers run, 0 Lean builds run** |
| **Predecessor** | `research/daytona-2026-12-08/DAYTONA_CROSSCHECK_ROUND22.md` (this round), `research/ROUND21_MANIFEST.md` |

---

## 1. Milestones proposed for this release

Each row names the module that carries the claim. **Read the "status" column before quoting anything** — two of the
six are only *half* closed and one is a resource-classed module, not a standard one.

### M-1 — Case I: the 15th family, and the full-linear-excess count reaches 15
The Case I programme reaches **`15 proved = 14 standard + 1 resource-classed`**, superseding every "14 proved =
13 standard + 1 resource-classed" sentence in rounds 19–20.

| | |
| :--- | :--- |
| Carrier | `scratch-codex/persist-d/CaseI82Fam14ClosureCaseSplit.lean` (22:07), family `(7t−1, 6t−1)`, `q = 5` |
| Gate | standard `-M1536`, peak ≈ 1.51 GiB; round-22 gate log `research/gate-logs-2026-12-09-round22/CaseI82Fam14ClosureCaseSplit.lean.log` (empty → clean) |
| **Status** | **PROVED**, but the 15th family is **resource-classed**, not standard. Any count must read `15 = 14 + 1`, never `15 standard`. |
| Superseded partials (kept on disk as the declared-partial trail, **not** as the theorem) | `CaseI81Fam14PotentialClosure`, `CaseI82Fam14EastBandClosure` (13/54 classes) |

### M-2 — Front C: the rank-cap ledger is honestly closed
`Round130RankThreeRefuted` proves `RankCapThree 3` is **FALSE**, kernel-checked on the explicit witness `cex3`
(black on `{(0,1),(1,0),(3,0),(3,1)}`, ant at origin facing north): `rUsedUpTo cex3 22 = 3` while
`undMult cex3 22 (1,0) (1,1) = 4`, directed (`4` forward / `0` reverse). Anti-monotonicity in `r`
(`rankCapThree_false_of_ge_three`) kills every rung `r ≥ 3`; `rankCapThree_zero` is proved TRUE (tree regime,
`undMult ≤ 1`).

| | |
| :--- | :--- |
| **Status** | **CLOSED — and the closure is a refutation, not a victory lap.** No universal cap claim survives anywhere. |
| Must be stated with the release | `RankCapThree 1` and `2` are **NOT proved**. The 3.58 M-board census only failed to refute them, and a finite census can never prove a `∀`. |
| Credit | witness from `persist-c/rank3_mult_census.py` |

### M-3 — Front A: the width ladder is closed to `n = 192` (and beyond, to `n = 186+`)
| module | rungs | shape |
| :--- | :--- | :--- |
| `A287WidthOneHundredEightyEightToNinetyTwo` | `n = 188` (`M = 94 = 2·47`), `n = 192` (`M = 96 = 2·48`) | **realized** by cut-location-separated family pairs (`fortySevenFold4` + `survivorPlusAtoms94`, `fortyEightFold4` + `survivorPlusAtoms96`) |
| same | `n = 190` (`M = 95 = 2·47+1`) | **genuine universal obstruction** `no_spinCompatible_ninetyFive : ¬ ∃ B : Block, SC 95 B` — a `¬∃` over **every** block, instantiated from A239's general odd-half-width parity-cut theorem at `m = 47` |

**Status**: PROVED; gate `EXIT=0`, 7 s, 28 prints / **14 axiom-free**, axioms exactly `[propext]`×2 +
`[propext, Quot.sound]`×10, **zero `Classical.choice`**. Note the honest form of "complete": a `¬∃` over all blocks,
*not* a failed witness search (contrast `Structural84`). File disclaims all trajectory-level statements in its header.

### M-4 — Front B / B′: layer-table period lower bound + slack structure + the `w208` **off-midpoint** realisation
Four separate results; **keep them apart**:

| claim | module | status |
| :--- | :--- | :--- |
| Layer-table **period lower bound** at span six, sharp, with **no span hypothesis at all**: `4m + 12 ≤ P`; odd `m` ⟹ `4m + 14 ≤ P`; `ResidualGapThree ⟹ 4m+16 ≤ P ↔ 2m+4 ≤ wordGrowth` | `S80LayerTableSpanSixSharpConstants` (278 lines, axiom-free) | PROVED |
| All-span master bundling span-8 gate → `S72`, parity `(topLayer − botLayer) % 2 = 0`, gap-five reduction, span-six kill `ResidualGapThree → S75` and `span = 6 → S76`, plus unconditional `4·m + 12 ≤ P` | `S79LayerTablePeriodAllSpansMaster` (207 lines, 5 prints / 3 axiom-free) | PROVED |
| **Slack structure**: `slack = \|v_N − c\|` for even `m`; `even_slack_ge_one_of_odd_residue`; `even_slack_ne_one_of_even_residue`; `even_slack_ge_two_off_midpoint_of_even_residue`; `even_master` (residues exhaustive) | `BP139WordLevelStrictness` | PROVED |
| **`w208` off-midpoint realisation**: `def w208 := TwoCellDiagonal.stdHighwaySE` read at `P = 208`; `ConsistentWord 208 w208`, `wordDrift 208 w208 = diagDrift 4`, and **`tailVoltageSlack 4 208 w208 = 2`** — the abstract class minimum is *attained by an actual word* | `BP141EvenAttainmentWordProbe` (267 lines, 11 `#print axioms`, `sorryAx` = 0, 1 axiom-free) | **PROVED** |

> ### ⚠️ `w208` MUST be described as **off-midpoint**, never as "midpoint"
> `w208` is an **off-midpoint** word: `v_N = 6 ≠ 8 = c`, slack exactly `2`, so
> `even_offmid_min_two_realised_by_word : ∃ m P (w : Nat → Bool), EvenOffMidpointWordRealised m P w ∧ tailVoltageSlack m P w = 2`.
> The **midpoint half (`slack = 0`, `v_N = c`) is still OPEN** — neither realised nor refuted. Both standard
> instances are *proved not* midpoint words (`w104_not_midpoint`, `w208_not_midpoint`), and `EvenMidpointWordOpen` is
> carried as a bare `Prop`. Any release text that says "the even-`m` slack question is settled" is **wrong**; it is
> *half* settled (off-midpoint CLOSED, midpoint OPEN).
> This also **supersedes** `B140`'s "Honest note" sentence *"No certified word realising the even/`c+N`-even
> off-midpoint class is known"*, which is now false and must read: *"was not known at B140; realised by `BP141.w208`."*
> Supporting census: `BP140` slack census → **0 counterexamples** to the identity over the search space explored.

### M-5 — Front D: Structural97 / Structural98 band classification
| module | scope | status |
| :--- | :--- | :--- |
| `Structural97LowerHalfR7BandSumMasterV2` (311 lines, 11 prints / 5 axiom-free) | `r = 7` lower-half master now **7/7** bands. Band-7 cap class provably disjoint in general (`cap95 a b ≠ 5b+11 ∧ ≠ 5b+10 ∧ ≠ 5b+4` under `35 ≤ b`, `b % 14 = 7`, `2b < a`, `a % (2b) = 7`), three independent arithmetic arguments | PROVED |
| `Structural98UpperR9BandClassification` | `r = 9` **upper-half** band master, `s97`-style per-band hypotheses, 19 prints / 7 axiom-free, 1–2 s | PROVED |

Notes that must survive into the release: band 7 is gated by `35 ≤ b` (its regularity regime) and by nothing else;
the degenerate pair `b ∈ {7,21}` is **excluded by hypothesis, not silently covered** (`s97_band_seven_degenerate_caveat`
records `m95 7 = −14`, `m95 21 = 0`); band 7 has **no** `gcd = 1` members at all (`s97_band_seven_no_gcd_one`).

### M-6 — Front C: `Round132` rank-window gate
`Round132RankWindowThreeGate` — Lead re-gate `EXIT=0`, 3 s, 0 errors, 0 warnings (`-DwarningAsError=true`),
**25 `#print axioms` targets, 0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 custom axiom**; axiom sets
`[propext, Classical.choice, Quot.sound]`×6, `[propext, Quot.sound]`×2, **14 axiom-free lines**. Companion:
`Round131RankWindowIntervalStructure` (388 lines, 21 prints / 9 axiom-free) gives the exact maximal rank intervals of
`tbBoard` on `N ∈ [8,40]` — rank 1 on `[8,12]`, rank 2 on `[13,14]`, rank 3 on `[15,22]`, rank 4 on `[23,27]`,
rank 5 on `[28,29]`. **Finite-window only**, stated in the file's own header.

---

## 2. Asset manifest (what would actually ship)

| path | what it is | freezes? |
| :--- | :--- | :--- |
| `artifact/frontiers-2026-12-08/` | the release tree: **61 `.lean` modules**, 38,923 lines, **1,683 `theorem`/`lemma` declarations**, across Fronts A (9) / B (7) / B′ (6) / C (21) / D (16) + `audit-v02` (2) | yes |
| `artifact/frontiers-2026-12-08/SHA256SUMS.txt` | **86 entries**, verified `86/86 成功` from the repo root (`sha256sum -c`) | yes |
| `artifact/frontiers-2026-12-08/docs/preprint_v2_2026_12_08.{md,tex,pdf}` | the shipped paper (PDF 651,653 B) — **predates every milestone in §1** | yes, but see **G-4** |
| `artifact/frontiers-2026-12-08/docs/theorem_registry_2026_12_08.md` | machine-audited theorem registry | yes |
| `artifact/frontiers-2026-12-08/tools/` | certified LRAT pipeline (`sat-m1/`, CaDiCaL 3.1.0 `--lrat` + `cake_lpr`), Cube-and-Conquer (`sat-c2c/`), CUDA two-black-cell explorer (`cuda-ant/`), Front D/A wide scanners (`daytona-jobs/`) | yes |
| `scripts/reproduce_round21.sh` | 367-line, dependency-free (bash + coreutils + `grep`) **one-command replay of the round-21 seven-module hard gate**. Refuses `lake`, refuses `SingleBlackEarly`/`SingleBlackFull`, refuses to invoke the ungated real Lean binary, writes **only** into a fresh `research/gate-logs-REPRO/`, never touches git | yes |
| `research/ROUND21_MANIFEST.md` | 226-line reproducibility record for that gate: verdict `TALLY: 7 PASS / 0 FAIL (of 7 modules)`, exit 0, toolchain `Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9)`, plus an explicit "what the gate does **not** establish" section | yes |
| `research/daytona-2026-12-08/` | the Daytona RTX 5090 measurement archive (42 files: `SUMMARY.md` + 4 top-level + 38 in `sat-logs/`) and this round's `DAYTONA_CROSSCHECK_ROUND22.md` | yes |
| `.zenodo.json` | Zenodo metadata — **currently stale, see G-6** | must be regenerated |

---

## 3. Trust boundary statement (proposed final wording)

- **Pure kernel `[K]`**: every `.lean` module in `persist-a-width/`, `persist-b/`, `persist-bprime/`, `persist-c/`,
  `persist-d/` and `audit-v02/` is pure-kernel. Verified **by byte audit this round** with a nesting- and
  string-aware scanner over all **61** files: **0 `sorry`, 0 `native_decide`, 0 `axiom` declarations** at code level
  (all textual hits are docstring prose such as *"no `sorry`"*).
- **`native_decide` leaves**: none in the artifact. Where a `decide` leaf is used it is a **kernel reduction**, not
  `native_decide`, so the Lean compiler/runtime is **not** added to the trust base. Two modules raise
  `maxRecDepth 1000000` / `maxHeartbeats 0` (`BP141`, `B140`), making their `decide`s unbounded in wall time but
  **still kernel reductions** — trust base unchanged.
- **SAT / LRAT `[S]`**: the repo's own certified path is CaDiCaL 3.1.0 `--lrat` + formally verified `cake_lpr` with
  explicit `box complete?` labelling. **This is a different CaDiCaL from the Daytona host's** — see **G-3**.
- **Open conjecture discipline**: the general finite-initial-state Highway Conjecture **remains open**. Nothing in
  this release proves it. All results are unconditional structural obstructions, parametric depth bounds, topological
  rank gates, and machine-checked witnesses — plus one honest refutation (M-2) and two honestly-open named `Prop`s
  (the `w208` midpoint half, and `RankCapThree 1`/`2`).
- **Daytona measurement caveat**: every Daytona `wall time` figure is **contended** (ParaFROST was GPU-resident for
  100 % of the 1,382 s campaign). The error is provably **one-sided** (measured ≤ free) and **no numeric bound
  exists**. Counts, histograms, verdicts and digests are unaffected.

---

## 4. What is deliberately **not** claimed

- The Highway Conjecture. (Open.)
- The even-`m` midpoint case `slack = 0`. (Open — `EvenMidpointWordOpen`.)
- `RankCapThree 1` / `RankCapThree 2`. (Open — census only.)
- Any per-pair `T_entry` statistic outside the Daytona top-50 tables. (Not archived; permanently unreproducible.)
- Any "uncontended" runtime figure from Daytona. (No uncontended re-run exists.)
- That `P = 96` on GPU was *slow*. It was **never tested** (51-byte `unknown SM` warning); `P = 100` on GPU is a
  *different* fact — **unfinished**, cut mid-search. Do not merge the two.
- That `s UNSATISFIABLE` from the Daytona SAT sweep means "no highway of period `P` exists". It means **"no such word
  of period `P` inside this bounded box"** (`z ∈ [-10,10]`, `u ∈ [-20,12]`, drift `(-2,-2)`, `--free-start --plain`).

---

## 5. 🚦 RELEASE GATES — **all must be closed before publishing**

> **Current tally: 1 CLOSED / 1 PARTIAL / 6 OPEN** (of 8). A release cannot be cut with any gate open or partial. Each
> gate lists the *exact* condition and how it is checked.

| # | gate | required condition | current measured state | status |
| -: | :--- | :--- | :--- | :-: |
| **G-1** | **`sorryAx` = 0 in every module** | zero `sorry` tactics, zero custom `axiom`, zero `native_decide` across the shipped tree **and** across every module newly promoted by this release | artifact tree: **0 / 0 / 0 over 61 files** (nesting- and string-aware scan). New milestone modules (`BP141`, `Structural98`, `CaseI82`, `A287`, `S80`, `Round132`) each carry a **per-file Lead gate** with `sorryAx` = 0, but there is **no consolidated audit pass** over the enlarged union — the audited total is still `227 + 8 post-v2.0` and this round's 25 gate-passing modules remain **candidates** | ⚠️ **PARTIAL** — artifact CLOSED, promotion path OPEN |
| **G-2** | **`#print axioms` present for every public theorem** | every public `theorem`/`lemma` covered by an emitted `#print axioms` line | artifact: **457 `#print axioms` lines across 32 of 61 modules**; round-21 gate manifest records the per-module targets for the 7 gated modules | ✅ **CLOSED** for the artifact (count is present and stated). ⚠️ The 29 modules with **no** `#print axioms` must either be shown to contain no public theorems or be annotated — **currently unstated** |
| **G-3** | **Daytona's CaDiCaL identity disclosed in the release note** | the release text must say, in the release note itself, that the two Daytona UNSAT verdicts produced by CaDiCaL rest on a solver **identified only by filename** | Measured: `P64_cadical.out` and `P74_cadical.out` are **16 bytes each**, containing only `s UNSATISFIABLE` — **no banner, no `--version`, no build, no commit, no timing**. The only `CaDiCaL` string anywhere in `sat-logs/` is an *error message* in the junk launch `P_cadical.out`. **Disclosure text has not yet been written into any release body.** | ❌ **OPEN** — must be *written*, cannot be fixed (the data does not exist) |
| **G-4** | **PDF built for the current milestone set** | a PDF whose source contains §1's milestones | The only PDF in the artifact is `docs/preprint_v2_2026_12_08.pdf` (651,653 B, mtime `12月 8日 21:56`) and its source has **0** occurrences of `w208`, `Structural97`, `Structural98`, `Round132`, `n = 192`. The current text lives in `research/PREPRINT_V10_DELTA_V5.md` (79,425 B) which has them (`12 / 3 / 6 / 6 / 1`) and **has no PDF**. `pdflatex` and `xelatex` are both installed, so this is a build task, not a blocker of fact. | ❌ **OPEN** — PDF not built |
| **G-5** | **artifact `README.md` module counts corrected** | README must agree with the tree it describes | README says **"40 compiled pure-kernel Lean 4 modules (13,950 lines, 1,024 `theorem`/`lemma` declarations)"**; the directory actually holds **61 `.lean`, 38,923 lines, 1,683 declarations**. Four-way inconsistency across artefacts: README 40 / directory 61 / `.zenodo.json` 46 (1,221 theorems) / git HEAD `v0.2.1` 61 (1,685 theorems). | ❌ **OPEN** — count is wrong by 21 modules |
| **G-6** | **`.zenodo.json` regenerated** | title, description, `version`, module count and theorem count must match the shipped tree | Currently: `"title": … (v0.1.1)`, `"46 compiled pure-kernel Lean 4 modules (19,345 lines, 1,221 theorem/lemma declarations)"` — i.e. it still describes **v0.1.1**, two releases behind, with a third distinct count. It also advertises *"certified CaDiCaL 3.1.0"*, which is the **repo tooling** solver and **must not** be read as the Daytona solver (see G-3) — a sentence separating the two is required. | ❌ **OPEN** |
| **G-7** | **`SHA256SUMS.txt` covers the file whose counts are wrong** | the manifest must hash every shipped file | `SHA256SUMS.txt` has **86 entries, all verify** (`86 成功`), including all **61** `.lean` files — but `README.md` is **not** among them (`grep -c README SHA256SUMS.txt` → `0`), which is precisely why G-5's stale counts survived. Self-hashing is impossible, so the fix is to regenerate README **and** re-sign the manifest in one step. | ❌ **OPEN** — blocks G-5 sign-off |
| **G-8** | **documented line count is correct** | any stated line count must match `wc -l` | `SUMMARY.md` is **473** lines; this round's brief and `research/CAMPAIGN_STATE.md` both say **474**. | ❌ **OPEN** — documentation only, but it is a *number in a citable document* |

### Minimum publishing checklist (in order)
1. Close **G-5 + G-7** together: regenerate `artifact/frontiers-2026-12-08/README.md` from the tree, then regenerate `SHA256SUMS.txt`. *(Both are mechanical.)*
2. Close **G-6**: rewrite `.zenodo.json` for this version, including the two-solver CaDiCaL sentence.
3. Close **G-3**: write the CaDiCaL-identity disclosure paragraph into §3 of the release body. *(No data can be recovered; disclosure is the only remedy.)*
4. Close **G-4**: build a PDF from `PREPRINT_V10_DELTA_V5.md` and place it in `docs/`.
5. Close **G-1 (promotion path)**: run a consolidated `Canonical Audit` over the enlarged union so the new modules stop being "candidates".
6. Close **G-2** remainder: annotate or justify the 29 modules with no `#print axioms`.
7. Close **G-8**: correct 474 → 473.
8. **Then** obtain Lead sign-off, and only then create the GitHub Release / Zenodo record.

---

## 6. Suggested one-line release summary (for review, **not** for publication)

> *Langton's Ant formalization frontiers, 2026-12-08/09: a pure-kernel Lean 4 corpus (61 modules, 1,683 declarations,
> zero `sorry` / custom `axiom` / `native_decide`) closing the Case I 15-family linear-excess ledger, refuting
> `RankCapThree 3`, extending Front A to `n = 192`, sharpening the Front B/B′ layer-table period bound to `4m+12 ≤ P`
> with a word-tier off-midpoint `w208` slack-2 certificate, classifying the Structural97/98 bands, and shipping a
> one-command round-21 gate replay — corroborated by a contended RTX 5090 measurement archive whose CaDiCaL identity
> is undisclosed. **The Highway Conjecture remains open.***

---

**Document status: `NOT PUBLISHED — draft only, awaiting Lead sign-off`**
Gates: **1 closed (`G-2`) / 1 partial (`G-1`) / 6 open (`G-3`…`G-8`)** of 8. This draft authorises nothing.
