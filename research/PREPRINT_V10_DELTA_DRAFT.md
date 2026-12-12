# Preprint v10 — delta section DRAFT (post-v2.2 additions)

**Status**: DRAFT, not published, not for citation outside this repo. Written 2026-12-09 by a `pi` worker as
part of the v2.3 delta task. No `.lean` file, no build, no `pdflatex`, no GitHub/Zenodo action was performed.
**Sole source of truth for this draft**: `research/CAMPAIGN_STATE.md`,
`research/AUDIT_V23_DELTA_MANIFEST.md`, `research/daytona-2026-12-08/{SUMMARY.md,
DAYTONA_CROSSCHECK_2026-12-09.md, sat_results.log, sweep_results.log}`, plus read-only `wc -l` / `stat` on the
21 module files themselves. Every number below carries its source; anything not traceable is marked
**UNVERIFIED**.

---

## 1. Scope statement — what may be quoted, and what may not

The **only quotable canonical audited aggregate is Audit v2.2**:

> **v2.2 = 291 modules / 185,002 lines / 7,786 theorems swept / 1,737 completely axiom-free**
> verdict **PASS**, forbidden axioms `[]`, backdoor code hits `0`, source fingerprint `58fd0532748c61c6…`
> identical before and after, Lead re-run `EXIT=0` in 118.1 s, and independently reproduced by a second
> thread (same four headline numbers, `idempotency PASS`, `17:12`).
> Sources: `CAMPAIGN_STATE.md` (milestone section `17:15`, §G) and `AUDIT_V23_DELTA_MANIFEST.md` (baseline block).

**Everything in §2–§4 sits OUTSIDE that set.** The 21 modules in §2 are Lead-gated *individually*, by separate
`lean -M1536 -DwarningAsError=true -o` runs, and are **not** members of the frozen 291-module set. Their line
counts, theorem counts and axiom-free counts are **not** additions to `185,002` / `7,786` / `1,737`, and must
never be summed into them. The same applies to the Daytona GPU/SAT data in §4, which contains no Lean content
at all (`SUMMARY.md` §4.3).

**No v2.3 aggregate exists yet.** An audit delegate is producing it. Do not extrapolate, do not print a
`v2.3` row, and do not describe §2 as "already audited".

<<AUDIT_V23_PLACEHOLDER>>

Two standing caveats that travel with every figure below:

- **Line counts are snapshots of a live tree.** The v2.3 manifest's own line column is consistently
  `wc -l + 1` on disk (verified for all 17 manifest rows I re-measured: `A281` 886+1, `A282` 886+1,
  `A283` 1002+1, `S72` 768+1, `S73` 346+1, `S74` 308+1, `BP103M3` 128+1, `BP128` 685+1, `BP130` 832+1,
  `Round122` 956+1, `Round123` 1115+1, `Round124` 426+1, `Structural82` 2620+1, `Structural83` 292+1,
  `Structural84EvenB` 166+1, `Structural84EvenFullLinear` 3216+1, `Structural85` 3119+1). Treat the two
  conventions as differing by one, not as drift.
- **A PASS without a fresh `.olean` is not a PASS** (`A283`, `BP132`, `CaseI78Seventh`, `Round125-R4` all
  tripped this once). Freshness of all 21 files was re-checked read-only at draft time; see §6.

---

## 2. Lead-gated accepted modules outside v2.2

Every row: Lead-gated on the exact current file with `-M1536 -DwarningAsError=true -o <File>.olean`.
`EXIT` = compile exit code. `prints` = number of `#print axioms` output lines. `free` = theorems reporting
"does not depend on any axioms". Fronts: **A** even widths · **B** layer tables · **B′** gap-four ·
**C** rank gate · **D** oblique drift / lower half.

| # | Module | Front | EXIT | Lines | prints | free | Mathematical claim (one line) |
|---:|---|:-:|:-:|---:|---:|---:|---|
| 1 | `A282WidthOneHundredSixtyFourAndOneHundredSixtySix` | A | 0 | 887 | 75 | 23 | Closes even `n = 164` (`M = 82`) and `n = 166` (`M = 83`); odd half-width obstruction at `m = 41` (`2 ≤ Σ|sgn|`), inhabited `eightyThreeWitness`; **0 `Classical.choice`**. Even-`n` ladder closed 142→166. |
| 2 | `A283WidthOneHundredSixtyEightAndOneHundredTwenty` | A | 0 | 1003 | 68 | 19 | Adds the `n = 168` (`M = 84`) and `n = 120` (`M = 60`) towers, plus the honest **negative** `n = 8`/`n = 10` result (`M = 5` is the least half-width `≥ 4` the scheme cannot close; `n10_obstruction_local_not_global` proves it does not propagate); 0 `choice`. Ladder 142→168. |
| 3 | `BP130GapThreeBranch3B6BlackVFinalKill` | B′ | 0 | 833 | 7 | 1 | Kills the black-`v` / black-`s₀` / black-successor corner and **proves** `branch3B_span6_bottomSheet_arc` (dual of `BP122.topSheet_arc`); `BottomSheetDisplacement` remains a stated `def`, not a theorem (file §5). Honest-conditional. |
| 4 | `BP131PortVoltageLowerBounds` | B′ | 0 | 1005 | 49 | 6 | Genuine **lower** bounds on net port counts / voltages with attainment: `nonzeroNetPortCount_eq_four` (sharp), `k + ⌈m/2⌉ ≤ max_d v_d` attained on `stdHighwaySE` (`3+1+1 = 5`), `2·#{ℓ : u_ℓ ≥ 2} ≤ P`, and a kernel refutation that no `P`-proportional bound on `max v` exists (`13 ≰ 5`). |
| 5 | `BP132GapFourUnconditionalMaster` | B′ | 0 | 465 | 6 | 2 | `gap_four_unconditional` is **fully unconditional off `span = 6`** via `S71.s71_span_ne_six_forces_gap_four`; the `span = 6` case reduces to `hnoBlackV`, so `branch3B_span6_white_C0_v_black_false` is **conditional**. Quarantined once at `17:20` with **40 errors**, re-created `17:43`, passes. |
| 6 | `BP133BottomSheetDescent` | B′ | 0 | 582 | 7 | 2 | Black-`s₀` **descent dichotomy** proved outright; white-`s₀` 8-step `W-S-W-N-E-S-E-N` contradiction proved **modulo one fact** (`hs5_black`, a colour/rank-parity fact, not a displacement). |
| 7 | `CaseI78ThirteenthFamilyExcess` | D | 0 | 1704 | 48 | 5 | **13th disjoint infinite Case I family**: `(a,b) = (5t−1, 4t−1)`, `t ≥ 4`, full linear excess `13t − 4 + 2⌊(t−1)/2⌋ ≤ H`; `pairwise_disjoint_with_12` proved against `CaseI74.Fam1..Fam12`. Superseded quarantine: the earlier same-named `139,436 B` attempt had 76 errors. |
| 8 | `Round123RankTwentyFourAndFiveEdgeDeficit` | C | 0 | 1116 | 36 | 17 | Rank-24 rung plus the first `|L′| = 5` multi-edge revisit deficits (Front C rung ladder extension). *Detail beyond the gate verdict is thin in the campaign record.* |
| 9 | `Round124RUsedUpToThreeWindowGate` | C | 0 | 427 | 21 | 12 | `rUsedUpTo ≤ 3 → N ≤ 15 → mult ≤ 4`, plus the rank-intrinsic and exact-rank forms; rung ladder `rUsedUpTo ≤ k → N ≤ 4k+3 → mult ≤ k+1` for `k = 0..3`, each rung inhabited. Gate value 4 is **loose** (see §3). |
| 10 | `Round125ThreeWayConservationSharpness` | C | 0 | 317 | 20 | 16 | Unconditional three-way conservation `(V−1) + rUsed + revisit = N`; sharpness at `rUsed = 0..3`; rank-3 tightness at `N = 14`; rank-4 refutation at `N = 15` (`¬(3 ≤ 2)`). |
| 11 | `Round125RUsedUpToThreeRankFourGate` | C | 0 | 488 | **UNVERIFIED** | 11 | Rank-4 cycle/edge-vertex gate for `rUsedUpTo ≤ 3`. Passed only after a **1-token** fix (a stray `-/` at line 304 closing the docstring early, leaving 3 errors); nothing mathematical touched. Print count not recorded in the campaign log. |
| 12 | `Round125RankFourFiniteWindowGate` | C | 0 | 440 | 22 | 17 | Rank-4 finite-window gate: gate value **5 is not attained anywhere**; sharp constant **3**, attained (`blank` @ `N=17`, `mult((0,0),(−1,0)) = 3`; `twoBlack` @ `N=27`). Finite four-board scan, not a theorem (§3). |
| 13 | `S72LayerTableSpanEightGate` | B | 0 | 769 | 20 | 6 | Exact `span = 8` gate table, both gate-vanish laws, `2·Σ_ℓ u_ℓ = P`, checkerboard parity `2(2N+m) = P`, and a **conditional** gap-five package on the named `SpanEightObstruction`. |
| 14 | `S73LayerTableSpanParityAndGapFiveReduction` | B | 0 | 347 | 13 | 2 | **Span is always even** ⇒ `span = 9` is parity-forbidden (no gate table exists); and `s73_residual_gap_four_span_ten_false` kills `span = 10`, narrowing the gap-four residual `{4,6,8,10} → {4,6,8}`. Renamed from `...SpanNineGapFiveUnconditional`, a name its own content disproved. |
| 15 | `S74LayerTableGapFiveParityMaster` | B | 0 | 309 | 11 | 4 | `s74_gap_five_unconditional_off_finite_table`: any gap-five failure forces `span ∈ {4,6,8}`. Explicitly does **not** eliminate the residuals on spans 4, 6, 8. |
| 16 | `S75GapThreeSpanSixKill` | B | 0 | 354 | 13 | 3 | **Honest non-kill**: derives the `span = 6` census and proves it is *consistent* with the universal laws; proves `ResidualGapThree ⟺ (Branch3B6WhiteVCase ∨ Branch3B6BlackVCase)` and, white-`v` being dead (`BP129`), isolates `Branch3B6BlackVCase` as unique survivor. |
| 17 | `Structural82LowerHalfR5FullLinear` | D | 0 | 2621 | 86 | 16 | Full-linear lower-half law at `r = 5` (parametric ladder, the `Structural77`-style template later reused at `r = 6` and `r = 7`). |
| 18 | `Structural84LowerHalfR6EvenFullLinear` | D | 0 | 3217 | 44 | 7 | Lower-half `r = 6`, even `b`: excess law `E84 b = b − d84 b` with `d84` closed over the 6 residues mod 12; `2a + m84 b ≤ H` proved for 4 concrete instances (`(22,8)`, `(26,10)`, `(30,12)`, `(34,14) → 78 ≤ H`), plus `even_b_class_not_forbidden_by_parity` and three even-drift `ConsistentWord` witnesses. |
| 19 | `Structural85LowerHalfR7FullLinear` | D | 0 | 3120 | 38 | 12 | Exact `r = 7` law `2a + eP(b,7) ≤ H`, `eP = b − d85(b)`, `d85` closed over 12 classes mod 14 (`b ≡ 0,7` excluded by coprimality). Non-vacuous content is **only `b = 9, 11`** (`50 ≤ H`, `67 ≤ H`); even-`b` branch disclosed vacuous. |
| 20 | `Structural86LowerHalfR7OddThreeCap` | D | 0 | 802 | 40 | 15 | Three-cap framework (`d86`/`m86`/`cap86`, six closed forms): caps `{2,3,9}` proved and jointly exhaustive, even-`b` branch vacuous, one inhabited instance per cap class (`(37,15) ⇒ 87 ≤ H`; `(41,17) ⇒ 96 ≤ H`; `(53,23) ⇒ 120 ≤ H`). Parametric ladder **deferred** (§3). |
| — | `Structural84LowerHalfR6EvenB` | D | 0 | 167 | 10 | 6 | **No claim.** Disclosed negative result, *not* promoted into the audited frontier set and *not* counted in any theorem total (§3, item 1). Listed here only so the delta table is complete and the gap is visible. |

**Rows: 21; rows carrying a quotable mathematical claim: 20.**
Line counts are `wc -l` measured read-only on disk at draft time; the v2.3 manifest's column is +1 for all 17
rows it covers (see §1). `BP132`, `BP133`, `Round125RankFourFiniteWindowGate`, `Round125*`, `S75`,
`CaseI78Thirteenth`, `Structural86` are **not** in the manifest's `NEW_IN_V23` 17 — they post-date or post-empty
its freshness window, so their line figures here have no manifest counterpart to cross-check against.
Axiom-free counts are the **Lead's** measured values; where a delegate or an independent gate round disagreed,
the Lead figure is quoted and the disagreement is recorded (`CAMPAIGN_STATE.md` §F: `A282` 75/23 vs 61/14,
`S72` 20/6 vs 16/2 — the second reader reconciled from stale artefacts).

---

## 3. ★ Honest negative / open results

This section exists because a delta section that lists only the twenty passes would misrepresent the state of
the campaign. Each item below is a *limitation of what was proved*, stated by the author or by the Lead gate,
not a defect discovered afterwards.

1. **`Structural84LowerHalfR6EvenB` — no non-vacuous depth bound.** The module's only exclusion is the odd-`b`
   parity vacuity `no_consistent_word_r6_odd_84`; its "witnesses"
   (`witness_arithmetic_{22_8,26_10,30_12,34_14,38_16}_84`) are **arithmetic satisfiability only, not
   `ConsistentWord` witnesses**. The exact (C′) DFS oracle found **0 genuine `ConsistentWord`s for even `b`**
   (drift `(8,−22)` at `P ∈ {40,44,48}`; `(10,−26)` at `P ∈ {52,56}`; 16/16 cells exhaustive,
   `complete = true`). The level-walk relaxation does admit nonzero-drift walks, but each fails the true
   colour law at phase `i = 2`. **Verdict: parity-vacuity statement only — this is not a depth theorem and
   must not be counted as closing the even-`b` case.**
2. **`CaseI78SeventhFamilyLinearExcess` — conditional only.** The file compiles clean (486 lines, `EXIT=0`,
   5 axiom-free) but its entire new excess claim is guarded by the named hypothesis `excess_law78`; the
   theorems are literally named `..._conditional`. Unconditional content is limited to the window, coprimality,
   injectivity, the `a + 2b ≤ H` base bound, 5-family disjointness and 4 witnesses. **The Case I family count
   therefore stays at twelve**, plus the single new 13th family from `CaseI78ThirteenthFamilyExcess`
   (row 7). A module whose only new mathematical claim is a named hypothesis is a conditional draft.
3. **`Structural86` — three caps, not a ladder.** Delivered: the three-cap framework, caps `{2,3,9}`,
   joint exhaustiveness, even-`b` vacuity, and three concrete inhabited instances. **Not delivered**: the
   parametric `r = 7` odd-`b` closure/recurrence ladder (`closure86` / `recurrence86` /
   `lower_half_r7_odd_full_linear_excess`). A grep confirms those names appear **only in the file's own
   prose**. **Do not report the `r = 7` odd ladder as proved.** (`r = 8` is vacuous — `a ≡ b (mod 2)` is
   required and `gcd(8,b) = 1` forces `b` odd — so it must not be attempted at all.)
4. **`Round125` — the rank-4 gate value 5 is not attained.** Across all four reference boards' exact rank-4
   windows (`blank` [15,22], `singleBlack(0,0)` [16,23], `twoBlack` [23,27], `twoBlackDiag` [16,23]) the peak
   undirected multiplicity is `maxUndMult = 3`; the **sharp constant is 3**, the same as rank 3, and 3 *is*
   attained (`blank` @ `N = 17`; `twoBlack` @ `N = 27`). This is a **finite four-board scan, not a theorem**.
   The window-free `rUsedUpTo s N ≤ 3 → mult s N (u,v) ≤ 3` gate and unconditional `MultLeRankAddOne` remain
   open.
   **CORRECTION (added 18:05, superseding the earlier reading of this row):** the conjecture that this scan
   suggested — *the undirected multiplicity cap is rank-independent and equals 3* — is **REFUTED**. An
   independent exact census (`scratch-codex/persist-c/rank5_mult_census.py`, 728,240 `(board,N)` pairs,
   0 violations of the conservation identities) found `maxUndMult = 4` at rank 4 and rank 5 and `5` at rank 6:
   board `{(-1,-1),(-1,0),(0,0)}` @ `N = 21` (`undMult = 4`), `{(-2,0),(-2,1),(-1,1)}` @ `N = 26` (`4`),
   `{(-1,-1),(-1,2),(0,2)}` @ `N = 37` (`5`). So "sharp constant 3" is a **property of the four reference
   boards**, *not* a rank- or board-independent law, and it must not be quoted as one. The real structure is a
   **nondecreasing staircase** in `N` whose plateau end is set by window reach: all 326 boards with ≤ 2 black
   cells do keep cap 3 at every rank ≤ 8. Crucially the refutation does **not** touch `Round125`'s theorems:
   their gate envelope is `undMult ≤ rUsedUpTo + 1`, never violated (4 ≤ 6, 5 ≤ 7). A Lean `decide`
   formalization of the counterexamples is in flight (`Round126MultCapThreeRefutation`).
5. **Front B and Front B′ both terminate in the same single unproved lemma**, `BottomSheetDisplacement`
   (`wordPos e = wordPos u + (0,−1)`, stated as a `def` in `BP130` §5). `BP132` is a master **only**
   conditionally; `BP133` closes the black-`s₀` branch outright but leaves `hs5_black`. The Lead explicitly
   retracted an earlier guess that this was "a short proof the two delegates under-specified"
   (`CAMPAIGN_STATE.md` §K): the available `Phi` law constrains layer + a ±1 direction offset, whereas the
   claim is about absolute `wordPos`, so the displacement must be *summed along the arc* using `BP118` level
   flow. Four consecutive attempts have stalled there. A possible bypass (discharging `hs5_black` through
   `stableRank` parity via `BP130:281` rather than through geometry) is a **hypothesis, not a result**.
6. **Two further caveats that must travel with §2.** `S72`'s gap-five package is conditional on the named
   `SpanEightObstruction` (and that hypothesis was itself narrowed by `S73` after `S72` closed).
   `S73`'s headline is a **negative** (span 9 does not exist), and `S75` is an explicit **non-kill**.

---

## 4. Appendix — Daytona RTX 5090 archive (empirical support only, no Lean content)

Sources: the five `>>> STAGE` blocks of `research/daytona-2026-12-08/sweep_results.log` (quoted in
`SUMMARY.md` §2B) and `sat_results.log`. All log timestamps are **UTC**; archive file mtimes are `+0800`.

### 4A. GPU exhaustive two-black-cell pair sweep (`ant_gpu`, 5 nested stages)

Board/radius are as logged; `max_steps = 500,000`; lock test `5 × 104 = 520` steps.

| Stage | radius `r` | cells `(2r+1)²` | states `C(cells,2)` | elapsed (s) | ant steps executed | throughput |
|:-:|---:|---:|---:|---:|---:|---:|
| R=32 | 32 | 4,225 | 8,923,200 | 9.760 | 99,882,778,835 | 10,233.81 Mstep/s |
| R=50 | 50 | 10,201 | 52,025,100 | 49.781 | 567,451,716,669 | 11,398.99 Mstep/s |
| R=64 | 64 | 16,641 | 138,453,120 | 126.462 | 1,494,957,211,843 | 11,821.37 Mstep/s |
| R=80 | 80 | 25,921 | 335,936,160 | 341.330 | 3,604,649,599,526 | 10,560.59 Mstep/s |
| R=100 | 100 | 40,401 | **816,100,200** | 808.926 | **8,719,929,573,884** | 10,779.64 Mstep/s |
| Σ (effort, **not** a state count) | — | — | 1,351,437,780 | 1,336.259 | **14,486,870,880,757** | — |

- The certified configuration count is the **largest** stage: **816,100,200** unordered pairs of cells of
  radius ≤ 100 (= `C(40401,2)`). **Never quote 1,351,437,780 as a state count** — the stages are nested, so
  that figure is a sum over stages. Same for the 14.49 × 10¹² steps: an effort figure.
- Result payload: **100.000000 %** classified `standard 104-highway` at every stage, with
  `locked/other word = locked/other drift = timeouts = boundary hits = 0` (20/20 zero counters). `(−2,−2)`
  drift share 65.87 % → 95.99 %; max entry delay `T_entry = 248,607`.
- SAT side (bounded box `z ∈ [−10,10]`, `u ∈ [−20,12]`, drift `(−2,−2)`, `--free-start --plain`):
  **6 × `s UNSATISFIABLE`** (`P = 50, 62, 64, 70, 74, 80`; 85,819 s total), **0 × `s SATISFIABLE`**,
  **1 × `s UNKNOWN`** (`p104_parafrost_gpu`, 85,619 s), **8 jobs with no verdict**. `s UNSATISFIABLE` is
  box-relative: it means "no such period-`P` word inside this box", not "no highway of period `P` exists".
  These are `\SAT`-grade rows (trusted encoding + trusted solver); no LRAT/LPR proof object was retained.

### 4B. The four material corrections — quoted **as corrections** to `SUMMARY.md`

These are findings of `DAYTONA_CROSSCHECK_2026-12-09.md` (independent, recomputed from raw logs). They are
**not** claims of this draft, and the original `SUMMARY.md` sentences must not be cited.

- **C-1 (D-1) — GPU time is 22.27 min, not 15 min.** `SUMMARY.md` §7 says the five nested stages total
  "15 min of GPU time". Recomputed: `9.760 + 49.781 + 126.462 + 341.330 + 808.926 = 1,336.259 s =
  **22.27 min**`; campaign wall clock `15:20:09 → 15:43:11 = 23 min 02 s`. "15 min" understates the GPU cost
  by ≈48 %.
- **C-2 (D-2) — the archive mtime range is `23:23:44 … 23:45:46 +0800`, not `23:44:36 … 23:45:46`.**
  `SUMMARY.md` §1 claims every archived file carries an mtime inside the latter interval. Recomputed census
  (42 archive files): **25 files** sit in an earlier copy batch `23:23:44 – 23:24:51` (`P80_*`, `P84_*`,
  `P88_*`, `P92_*`, `P96_*`, `p104_cpu_*`, `p104_parafrost.out`, `P_*`, all 9 `gen_*.log`) and **17 files**
  in `23:44:36 – 23:45:46`. The quoted interval excludes 60 % of the archive.
- **C-3 (D-3) — the newest artifact is `P74_kissat.out`, not `P100_parafrost.out`.** `SUMMARY.md` §1 says the
  newest artifact in the tree (`P100_parafrost.out`) was written 5 s before the shutdown stamp. Recomputed:
  `P74_kissat.out` mtime `15:45:41.895Z` → **4.11 s** before the `15:45:46.591Z` stamp (this is where the
  "5 s" belongs); `P100_parafrost.out` mtime `15:45:12.870Z` → **33.13 s** before, and it is neither the
  newest file nor 5 s from the stamp.
- **C-4 (D-4) — §3B agreement is `+8.9 … +28.7 s`, and all mtimes are copy times.** `SUMMARY.md` §3B says
  the four undecided CPU jobs' Kissat clocks "all agree to the second" with their file mtimes. Recomputed
  deltas: `P84` +10.50 s, `P88` +11.64 s, `P92` +8.88 s, `P96`(CPU) +17.31 s, `p104_cpu` +10.48 s,
  `P100`(CPU) +28.73 s — i.e. **+8.9 … +28.7 s**, not zero. Stronger: the mtimes are **archive-copy times,
  not solver write times** — `P80_kissat.out`'s own `DONE` stamp is `12:05:05Z` while its mtime is
  `15:23:48Z`, a 3 h 18 m gap, and all 42 mtimes form an alphabetical, 2–4 s-spaced copy sequence. §3B's
  *conclusion* (six jobs ran ~85 k s and were killed mid-search, no verdict) still holds, because it rests on
  the Kissat internal clocks and the missing `s` lines, both of which reproduce exactly.

Minor corrections also recorded by the cross-check, and carried here so nobody resurrects the originals:
`gen_*.log` sizes are 48–50 B (not 48–51); the top-50 coordinate bound is `|coord| ≤ 70` (not 62, witness
`(−28,70)` at rank 50, though all extremal `T_entry` values do already appear at `R = 64`); the quoted `sha1`
digests are not reproducible as stated, though the `R=80 ≡ R=100` byte-equality is confirmed; the histogram
tails are 11.24/4.88/3.03/1.96/1.26 % and 94.22–99.29 % (not "< 1.3 %" / "96.7–99.7 %").

**Headline integrity**: all 21 headline numbers in `SUMMARY.md` re-derive exactly (5 stage `states`,
5 `elapsed`, Σ, both ×10¹² ant-step figures, `816,100,200 = C(40401,2)`, the `6 / 0 / 1` verdict tallies, the
`15:45:46Z` shutdown stamp ≡ mtime `23:45:46 +0800`). Nothing was lost from the archive; every correction is
a mis-statement *about* intact logs. What the archive does **not** do: it proves no theorem, refutes nothing,
and touches no kernel claim.

---

## 5. Blockers — one line per front

| Front | The single thing standing in the way |
|---|---|
| **A** (even widths) | Nothing mathematical — only the next mechanical rung (`A284`+) needs to be generated and gated. |
| **B** (layer tables) | `BottomSheetDisplacement` (through `ResidualGapThree ⟺ Branch3B6BlackVCase`). |
| **B′** (gap-four) | The same lemma, one level up: `BP132` is unconditional only off `span = 6`, and `BP133` leaves `hs5_black`. |
| **C** (rank gate) | Unconditional `MultLeRankAddOne` — the sharp "3 at both rank 3 and rank 4" pattern is a four-board scan, not a proof. |
| **D** (oblique drift) | The parametric `r = 7` odd-`b` ladder (`closure86`/`recurrence86`), which `Structural86` states only in prose; `r = 8` is vacuous and must be skipped. |

---

## 6. Verification ledger for this draft

**Checked read-only at draft time** (2026-12-09), and the results:

- `mtime(.olean) ≥ mtime(.lean)` re-verified for all **21** files listed in §2: **21/21 fresh**
  (e.g. `A282` lean 16:14:12 / olean 16:27:36; `BP132` 17:43:57 / 17:48:18; `Structural86` 17:36:24 /
  17:40:48; `Round125R4` 17:36:57 / 17:36:57). None is a stale accept.
- `wc -l` measured for all 21 and for the 5 further manifest rows used in the §1 convention check.
- Arithmetic re-checked: Σ stage `states` = 1,351,437,780; Σ stage steps = 14,486,870,880,757;
  Σ stage wall = 1,336.259 s = 22.27 min. All three recompute exactly from `sweep_results.log`.

**UNVERIFIED in this draft** (do not quote as fact):

- `Round125RUsedUpToThreeRankFourGate` `#print axioms` line count — the campaign log records `EXIT=0`,
  0 errors, 0 forbidden tokens and 11 axiom-free, but never the print total.
- The *content* summaries of `Round123` (rank-24 / `|L′| = 5` deficits) are one line of campaign prose with
  no per-theorem breakdown; the row is a name-level description only.
- Line counts for `BP132`, `BP133`, `Round125*`, `S75`, `CaseI78Thirteenth`, `Structural86` are my own `wc -l`
  reads, **not** cross-checked against any manifest row (they are absent from `NEW_IN_V23`).
- No v2.3 aggregate figure — deliberately absent (`<<AUDIT_V23_PLACEHOLDER>>`). The v2.3 manifest's own
  corrections (`Structural83` must be dropped as vacuous; `BP128` and `Structural84EvenB` re-checked at build
  time) are **not yet applied**, so the 17-module list is a proposal, not a set.
- The Daytona `P = 80` / `P = 84` / `P = 104` CNF sizes are `unverified` in the archive itself (missing
  `gen_80.log`, `gen_84.log`, and no `gen_104` equivalent); the 998-clause header/parser gap at `P = 100` is
  unresolved. Repeated here rather than silently dropped.

**Cross-file contradiction found while drafting** (recorded, not resolved): `CAMPAIGN_STATE.md:278` describes
Daytona as "RTX 5090 + 16 EPYC vCPUs + 128 GiB RAM", while the ParaFROST banner inside the archive reports
"AMD EPYC 9654 96-Core" with 253 GB visible and `sat_results.log:21` reports `target_cpu=14`. The three can be
reconciled physically (96 cores, 16 vCPUs allocated, 14 used, 253 GB host RAM) but they are not interchangeable
— cite the log line, never the prose. (This is the cross-check's D-9 conflict, which it explicitly placed
outside its own scope.)
