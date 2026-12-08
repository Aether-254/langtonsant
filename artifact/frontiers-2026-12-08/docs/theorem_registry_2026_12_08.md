# Automated Theorem Registry & Preprint Priority Audit

**Date:** 2026-12-08 (session cutoff 19:10 local)
**Scope:** `scratch-codex/persist-a-width/`, `persist-b/`, `persist-bprime/`, `persist-c/`, `persist-d/`
**Supersedes:** the theorem inventory rows of `outline_2026_12_07.md` **for Fronts A / B / B′ / C / D only**.
The main-library rows A1–A44 of that outline (LangtonsAnt, PeriodicWords, SingleBlack\[Early|Full\], PeriodicNative) are **unchanged** and are not re-audited here.
**Status of this document:** audit and planning only. It adds **no mathematical claim**; every row is a pointer to a compiled Lean 4 declaration. Nothing here is a proof.

> **Read this first.** `scratch-codex/` is listed in `.gitignore:7`. `git ls-files scratch-codex` returns **0 files**, the last commit predates all five fronts (`5eccbf9`, 2026-11-28 17:02), and no tracked file under `research/` or `drafts/` mentions `Structural35A3B`, `Round70NoStart`, `A221QuadEta`, `S47Sum` or `BP66Witness44`. **All 1,223 theorems audited below currently exist only as untracked, uncommitted, un-timestamped working files on one disk.** That is the dominant scooping risk, and §5 opens with it.

---

## 0. How this audit was performed (reproducible, read-only)

1. **File discovery.** 95 `.lean` files across the five trees; 52 of them are *content modules* (the other 43 are throw-away probes `*_probe*.lean`, `AxiomCheck*.lean`, `part*.lean`, `t*.lean`, `zz.lean`, `r*_axioms.lean`, `r*_sigs.lean`). Content modules carry all 19,278 lines of Front A/B/B′/C/D code.
2. **Compiled-ness.** A module is counted as *compiled* if and only if an `.olean` produced from it exists and is **newer than the `.lean`** (`stat`-checked; 44 modules, 35.35 MB). Modules with a retained `-DwarningAsError=true` compile log whose `#print axioms` output survives but whose `.olean` was not kept (`-o` omitted) are counted as *log-verified* and are listed separately — never merged into the compiled count.
3. **Trust scan.** Comments (`--`, `/- … -/`, `/-! … -/`, nested) are stripped, then the code is matched against `\bsorry\b`, `\bnative_decide\b`, `(?m:^\s*axiom\s)`. Result: **0 hits in code, in all 52 modules.** 27 modules mention the words *only* inside a self-describing header that asserts their absence (e.g. “no `sorry`, no `axiom`, no `native_decide`”); 25 modules mention them nowhere.
4. **Axiom-base cross-check.** 15 independent `#print axioms` logs (`A*.compile.txt`, `r68_*_axioms.log`, `r69_*_axioms.log`, `r70_escape_axioms.log`, `r33_*_axioms.txt`, `r34_*_axioms.txt`, `r35_a3b_axioms.txt`) were read. Every reported declaration depends on a subset of `{propext, Classical.choice, Quot.sound}`; several depend on nothing at all. **Zero occurrences of `sorryAx`** anywhere in the five trees (the only textual hits are `.py`/`.md` assertions that it is absent — a self-check, not a use).

Reproduce the scan:

```bash
cd D:/langtonsant/scratch-codex
python - <<'PY'
import glob,os,re
AUX=re.compile(r'(_probe\d*\.lean$|^AxiomCheck|^r\d\d_.*(axioms|sigs|axiomcheck)|^part\d\.lean$|^t\d*\.lean$|^zz\.lean$|^probe\d+\w*\.lean$|^s125_probe)')
PAT=re.compile(r'\bsorry\b|\bnative_decide\b|(?m:^\s*axiom\s)')
def sc(s):
    o=[];i=0;n=len(s);d=0
    while i<n:
        if s.startswith('/-',i): d+=1;i+=2;continue
        if d and s.startswith('-/',i): d-=1;i+=2;continue
        if d: i+=1;continue
        if s.startswith('--',i): j=s.find('\n',i);i=n if j<0 else j;continue
        o.append(s[i]);i+=1
    return ''.join(o)
fs=[f for d in ['persist-a-width','persist-b','persist-bprime','persist-c','persist-d']
      for f in glob.glob(d+'/*.lean') if not AUX.search(os.path.basename(f))]
print('modules',len(fs),'code hits',[f for f in fs if PAT.search(sc(open(f,encoding='utf-8').read()))])
PY
```

---

## 1. Audit verdict

| Check | Result |
| :--- | :--- |
| `sorry` in code (52 content modules) | **0** (25 files: zero occurrences at all; 27: only inside comments) |
| `axiom` declarations in code | **0** |
| `native_decide` in code | **0** — every finite check is `decide` / `decide +kernel` |
| `sorryAx` in any axiom log | **0** |
| Max axioms per declaration | `{propext, Classical.choice, Quot.sound}` |
| `Mathlib` / third-party imports | none (`Std`, `Lean.Elab.Tactic.Omega`, 6 first-party modules) |
| External import surface | 8 total: `LangtonsAnt`, `WidthLemmas`, `DriftRank`, `DiagonalReturnOrder`, `DiagonalRankZeroLane`, `PersistA.TwoGateDecomposition`, `Std`, `Lean.Elab.Tactic.Omega` |
| Compile warnings under `-DwarningAsError=true` | **1 known failure** (see §4-1) |

**Consequence for the paper.** The whole of Fronts A/B/B′/C/D is class `[K]` under the outline's §3 taxonomy. No `[N]` or `[S]` row is added by any Dec 7–8 round; the only `[N]` entry in the project remains `no_periodic_tail_native37` (5,481 native axioms, outline row A43) and the only `[S]` entry remains the bounded-box CaDiCaL table (row A44). **Do not let a caption imply the new rounds strengthen the native/SAT evidence — they do not touch it.**

---

## 2. Updated counts

### 2.1 Per-front ledger (content modules only)

| Front | Directory | Modules | Lines | Declarations | `.olean` present | Log-only | Trust |
| :--- | :--- | --: | --: | --: | --: | --: | :--- |
| **A** (width / (2,−2) rank order) | `persist-a-width` | 12 | 1,691 | **118** | 104 | 14 | `[K]` |
| **B** (diagonal `m = 3` layer tables) | `persist-b` | 6 | 2,217 | **112** | 112 | 0 | `[K]` |
| **B′** (port/voltage witness) | `persist-bprime` | 8 | 1,717 | **494** | 468 | 26 | `[K]` |
| **C** (theta / rank gate) | `persist-c` | 17 | 7,910 | **286** | 286 | 0 | `[K]` |
| **D** (Case II oblique drift) | `persist-d` | 9 | 5,743 | **213** | 213 | 0 | `[K]` |
| **Total** | — | **52** | **19,278** | **1,223** | **1,183** | **40** | all `[K]` |

Of the 1,223 declarations, **365 are generated enumeration leaves** in `persist-bprime/Round63Core.lean` (`leaf8_*` … `leaf11_*`, the exhaustive domain walk). The **human-authored** count is therefore **858**. Quote both numbers; a referee who opens `Round63Core.lean` will otherwise suspect padding.

### 2.2 Split by authoring window

| Window | Modules | Declarations |
| :--- | --: | --: |
| Dec 1 – Dec 4 (Rounds A211–A218, S42–S45, B′ 62–66, C 62–67, D 29–32) | 28 | **727** |
| **Dec 7 – Dec 8 (all rounds named in the brief)** | **24** | **496** |
| Total | 52 | 1,223 |

### 2.3 Dec 7–8 coverage map (every round in the brief, accounted for)

| Round (brief) | Modules compiled | Decls | `.olean` stamp |
| :--- | :--- | --: | :--- |
| `A219` | `A219Extract`, `A219Parity` | 57 | 12-07 23:34 / 12-08 00:07 |
| `A220` | `A220PortWalk` | 7 | 12-08 00:03 |
| `A221` | `A221QuadEta`, `A221SpinSym` | 17 | 12-08 18:29 / 18:52 |
| `BP66` | `BP66Witness44` | 46 | 12-07 23:45 |
| `S46` / `S47` | `S46Struct`, `S47Sum` | 43 | 12-08 00:11 / 19:02 |
| `Round68` | `Round68Chord`, `Round68Theta` | 22 | 12-07 23:47 (both) |
| `Round69` | `Round69Confined`, `Round69NonTheta`, `Round69Rank`, `r69_rank_defs`, `r69_rank_forest`, `r69_rank_gate`, `r69_rank_theta` | 127 | 12-08 00:08 → 18:18 |
| `Round70` | `Round70Escape`, `Round70NoStart` | 33 | 12-08 18:51 / 18:44 |
| `Structural33` | `Structural33Gap`, `Structural33Pot` | 42 | 12-07 23:28 / 23:41 |
| `Structural34` | `Structural34Q1`, `Structural34Tables` | 81 | 12-08 00:18 / 12-07 23:57 |
| `Structural35` | `Structural35A3B` | 21 | 12-08 18:44 |
| **Dec 7–8 subtotal** | **24 modules** | **496** | all `[K]` |

No round named in the brief is missing, and no Dec 7–8 module lacks an `.olean`.

### 2.4 Per-module index (all 52)

| Front | Module | Lines | Decls | Status |
| :--- | :--- | --: | --: | :--- |
| A | `A211QuotientPotential.lean` | 238 | 20 | olean |
| A | `A212BalancedCertificate.lean` | 40 | 3 | log-verified |
| A | `A213OccurrenceBridge.lean` | 64 | 3 | log-verified |
| A | `A215HierarchicalCertificate.lean` | 65 | 3 | log-verified |
| A | `A216ForcedTight.lean` | 30 | 3 | log-verified |
| A | `A217AffineOrder.lean` | 44 | 3 | olean |
| A | `A218RealRankOrder.lean` | 39 | 2 | log-verified |
| A | `A219Extract.lean` | 93 | 4 | olean |
| A | `A219Parity.lean` | 607 | 53 | olean |
| A | `A220PortWalk.lean` | 132 | 7 | olean |
| A | `A221QuadEta.lean` | 155 | 6 | olean |
| A | `A221SpinSym.lean` | 184 | 11 | olean |
| B | `S42.lean` | 331 | 18 | olean |
| B | `S43.lean` | 289 | 12 | olean |
| B | `S44.lean` | 437 | 17 | olean |
| B | `S45.lean` | 404 | 22 | olean |
| B | `S46Struct.lean` | 382 | 20 | olean |
| B | `S47Sum.lean` | 374 | 23 | olean |
| B′ | `Round62Core.lean` | 68 | 10 | olean |
| B′ | `Round63Core.lean` | 569 | 400 ⚙ | olean |
| B′ | `Round64Core.lean` | 129 | 7 | olean |
| B′ | `Round64Counter.lean` | 67 | 5 | olean |
| B′ | `Round65Core.lean` | 156 | 4 | log-verified |
| B′ | `Round65Covering.lean` | 101 | 11 | log-verified |
| B′ | `Round66Primitive44.lean` | 99 | 11 | log-verified ⚠ |
| B′ | `BP66Witness44.lean` | 528 | 46 | olean |
| C | `Round62.lean` | 229 | 11 | olean |
| C | `Round63.lean` | 200 | 8 | olean |
| C | `Round64.lean` | 857 | 24 | olean |
| C | `Round65.lean` | 432 | 23 | olean |
| C | `Round66.lean` | 805 | 17 | olean |
| C | `Round67.lean` | 999 | 21 | olean |
| C | `Round68Chord.lean` | 426 | 16 | olean |
| C | `Round68Theta.lean` | 244 | 6 | olean |
| C | `Round69Confined.lean` | 301 | 5 | olean |
| C | `Round69NonTheta.lean` | 694 | 26 | olean |
| C | `Round69Rank.lean` | 133 | 6 | olean |
| C | `Round70Escape.lean` | 603 | 26 | olean |
| C | `Round70NoStart.lean` | 337 | 7 | olean |
| C | `r69_rank_defs.lean` | 296 | 29 | olean |
| C | `r69_rank_forest.lean` | 312 | 15 | olean |
| C | `r69_rank_gate.lean` | 543 | 22 | olean |
| C | `r69_rank_theta.lean` | 499 | 24 | olean |
| D | `Structural29.lean` | 450 | 18 | olean (`olean29/`) |
| D | `Structural30.lean` | 587 | 22 | olean (`olean30/`) |
| D | `Structural31.lean` | 556 | 17 | olean (`olean31/`) |
| D | `Structural32.lean` | 504 | 12 | olean (`olean32/`) |
| D | `Structural33Gap.lean` | 841 | 26 | olean (`olean33/`) |
| D | `Structural33Pot.lean` | 343 | 16 | olean |
| D | `Structural34Q1.lean` | 1014 | 40 | olean (`olean34/`) |
| D | `Structural34Tables.lean` | 843 | 41 | olean (`olean34t/`) |
| D | `Structural35A3B.lean` | 605 | 21 | olean (`olean35a3b/`) |

⚙ generated enumeration leaves (365 of the 400). ⚠ single module failing `-DwarningAsError=true` — see §4-1.

---

## 3. Top 30 headline theorems (publication-ready)

All rows are trust class `[K]`: `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`, no `sorry`/`axiom`/`native_decide`/Mathlib. “Status” gives the artifact state of the module (per-module line counts are in §2.4).

| # | Module | Theorem | Trust | Mathematical significance (1 line) | Status |
| --: | :--- | :--- | :--- | :--- | :--- |
| **A** | | | | **Front A — the drift-`(2,−2)` translation-class rank programme** | |
| 1 | `A219Parity` | `parity_dichotomy`, `parity_dichotomy_defect` | `[K]` | A closed block matched in *both* starting parity states `σ∈{0,1}` has every signed imbalance zero and flow defect `(0,0)`. | olean |
| 2 | `A221SpinSym` | `spin_matchAt_iff_matchAtShift` | `[K]` | The column-spin operator `⟨ev,od⟩ ↦ ⟨od,rotateRight ev⟩` identifies the two parity conditions: “σ=0 on the spun block” ⇔ “σ=1 on the original”. | olean |
| 3 | `A221SpinSym` | `nonzero_defect_not_spin_matched` | `[K]` | A nonzero-defect block is admissible in **at most one** parity state — the admissible parity is forced, never a free choice. | olean |
| 4 | `A221QuadEta` | `classMult_quad_bound` | `[K]` | Unconditional class-multiplicity bound `4·classMult ≤ P² + P + 4` for every consistent drift-`(2,−2)` word — first multiplicity bound with no extra hypothesis. | olean |
| 5 | `A219Extract` | `rankEta_cumulative_gap` | `[K]` | Inside one translation class, `eta` grows by `≥ 8` per rank step — the bridge from a bounded window to a bounded rank index. | olean |
| 6 | `A219Extract` | `rankEta_window_bound` | `[K]` | A window of width `W` bounds the rank index by `W/8`; the finite replacement for the `A217.affine_slope_le` route the probes falsified. | olean |
| 7 | `A220PortWalk` | `cycle_ratio_unique` | `[K]` | `β = n/t` is the *unique* integer that closes the port-matching offset whenever the layer shift `t ≠ 0`. | olean |
| 8 | `A220PortWalk` | `qwalk_beta_cycle_constant` | `[K]` | `β` is constant along any budget-0 closed walk — the kernel form of the SCC-conflict obstruction (a single tight edge is *not* enough; probes falsified that). | olean |
| **B** | | | | **Front B — layer-table normal form for consistent diagonal words** | |
| 9 | `S46Struct` | `layerCount_telescope` | `[K]` | Layer normal form `n_ℓ = u_{ℓ−1} + u_ℓ` for every layer, in the anti-diagonal (`layer = 0`) setting. | olean |
| 10 | `S46Struct` | `crossing_balance` | `[K]` | Up-crossings of cut `ℓ↔ℓ+1` equal down-crossings: `u_ℓ = d_{ℓ+1}` (cyclic telescoping). | olean |
| 11 | `S46Struct` | `botPhases_length_eq_up_bot`, `topPhases_length_eq_up_below_top` | `[K]` | The extreme-layer counts are exactly the upward departures: `b = u_B`, `c = u_{T−1}`. | olean |
| 12 | `S47Sum` | `sum_layerCount_eq_twice_up` | `[K]` | Summation closure `P = 2·Σ_ℓ u_ℓ` over `[botLayer, topLayer)`. | olean |
| 13 | `S47Sum` | `two_dvd_P` | `[K]` | **Every consistent drift-`(2,−2)` word has even period** — a new parity obstruction on top of `8 ≤ g` and `P ≡ 4 (mod 8)` for the axial case. | olean |
| 14 | `S47Sum` | `two_mul_b_add_c_le_P` | `[K]` | `2(b+c) ≤ P` when the extreme layers are separated: `b+c ≤ P/2`, the counting half of the campaign's `c ≤ b` route. | olean |
| **B′** | | | | **Front B′ — port/voltage witness for the `m = 2` fibre** | |
| 15 | `BP66Witness44` | `witness_certificate` | `[K]` | End-to-end certificate for the primitive 44-event witness: 44-cycle, winding 1 (`xpos` grows by exactly 2), 30 returns of which 14 are rank-non-increasing, 8 `τ`-inverting, **none** depth-strict. | olean |
| 16 | `BP66Witness44` | `minimal_period` | `[K]` | 44 is the exact period of the witness orbit (no `0 < p < 44` is a period) — the certificate is not a multiple of a shorter one. | olean |
| 17 | `BP66Witness44` | `primitive`, `not_translation_invariant` | `[K]` | The witness is primitive in the exact Round-65 sense: `x ↦ x+1` is not a symmetry of the table, so “strict first returns satisfy rank+1” cannot force a `τ`-monotone rank layout. | olean |
| **C** | | | | **Front C — the theta rank gate `r ≤ 2 ⟹ mult ≤ 3`** | |
| 18 | `Round68Chord` | `second_transit_leaves` | `[K]` | **Demand-bit interlacing:** the colour bit at a corridor cell alternates, so a second transit of the same directed corridor `p→z` cannot leave towards the same `q`; with `z`'s only frame neighbours `p,q` the ant must leave the frame. | olean |
| 19 | `Round68Chord` | `chord3_pattern_leaves` | `[K]` | The 13-cell chord-3 witness pattern (`[0,4,8]` / `[1,5,9]` traversals, profile `(0,2,2)`) forces an escape — the cell-level separation of “real ant” from “pure theta”. | olean |
| 20 | `Round68Theta` | `mult_le_three_of_theta_door_bounded` | `[K]` | Round 67's one-way door is only consumed on the finite window `[0,N)`, so `mult ≤ 3` holds under a strictly weaker, time-bounded door hypothesis. | olean |
| 21 | `Round69Confined` | `mult_le_two_of_theta_confined` | `[K]` | Confined theta runs pay `mult ≤ 2`, but only at horizon `N+2`; the file also records the counterexample showing horizon `N` is false. | olean |
| 22 | `Round69NonTheta` | `no_straight_passage` | `[K]` | A confined run cannot cross a *straight* degree-2 frame cell (the ant always turns), so any frame with a straight cell is unwalkable — the geometric reason figure-8/dumbbell cores are vacuous. | olean |
| 23 | `Round69Rank` | `summary_rank_eq_qUsed` (⊂ `r69_rank_defs.rUsedUpTo_eq_qUsed`) | `[K]` | The cycle rank of the used graph equals the number of non-tree steps in the window: rank is a purely combinatorial (countable) gate. | olean |
| 24 | `Round70NoStart` | `mult_le_three_of_rank_le_two_nostart` | `[K]` | **`r(used) ≤ 2 ⟹ mult ≤ 3` with no `hstart` hypothesis** — the trajectory may begin outside the theta; the door is derived from rank after the first visit. | olean |
| 25 | `Round70NoStart` | `honeway_after_of_rank_le_two` | `[K]` | The post-`t₀` dynamic one-way door is *derived* unconditionally from `r ≤ 2` by the re-entry gate — no door is assumed anywhere. | olean |
| 26 | `Round70Escape` | `mult_eq_zero_of_theta_forever_confined` | `[K]` | Forever-confined theta forces `mult = 0`, not `2`: proves the `N+2` horizon of Round 69 is sharp and cannot be lowered to `N` by confinement alone. | olean |
| **D** | | | | **Front D — exact level-depth bounds for Case II oblique drift `(b,−a)`, `0 < b < a`** | |
| 27 | `Structural35A3B` | `a3b_depth_bound` | `[K]` | **Sharp boundary `a = 3b`:** `a + 2b ≤ H` for every `b > 0`, i.e. depth `5b−1` is impossible — closes the one point where Round 33's `a+2b+1` was unattainable. | olean |
| 28 | `Structural35A3B` | `oblique_drift_level_gap_caseII_unified` | `[K]` | **Zero-exception unified Case II theorem:** `a + 2b ≤ H` on the whole range `2b < a`, with `a+2b+1 ≤ H` off the boundary — one statement instead of a case split with an exception. | olean |
| 29 | `Structural35A3B` | `a3b_level_spread` | `[K]` | The same bound as a *spread*: some two phases of a consistent word differ by at least `a+2b` in level — a hypothesis-free corollary usable downstream. | olean |
| 30 | `Structural34Q1` | `q1_depth_bound` | `[K]` | **Parametric in `a`:** every consistent drift-`(1,−a)` word with `a ≥ 3` has level depth `≥ 2a − (a mod 2)`; one proof, infinitely many drifts, no finite table. | olean |

**Runner-ups (rank 31–38, keep in an appendix):** `Structural34Q1.no_drift_q1_of_depth_H0` (parametric potential `φ34`, discharged by `omega` alone), `Structural34Tables.three_ten_depth_twentytwo` (tight depth 22 for `(3,−10)`, +5 over the trap bound), `Structural34Tables.one_five_depth_nine` (`(1,−5)`: 9, was 8), `Structural33Pot.no_drift_of_potential` (the generic potential lemma every D-round reuses), `S45.corner_iff_rank` (turn type = `rank_i + i` parity), `Round69NonTheta.chain_mult_le_two_or_back` (chain arcs: `mult ≤ 2` or two reverse traversals), `Round70Escape.straight_visit_escapes_forever` (t=0 exception is sharp, not an artefact), `A211QuotientPotential.positive_cycle_impossible` (no positive-budget closed walk).

### 3.1 Exact hypotheses the paper must not drop

These statements are **conditional on `ConsistentWord`** (and on the level-maximality hypotheses `hMex`/`hmaxP`). They are necessary conditions, not exclusions:

- Front D rows 27–30: hypotheses are `ConsistentWord P w`, `wordDrift P w = (b,−a)`, `∃ i < P, lvl … = M`, `∀ j < P, lvl … ≤ M`, and the confinement `∀ m, M − H ≤ lvl (repeatWord P w) m`. The conclusion is a **lower bound on `H`** — it does not say “no such word exists”, it says “such a word must spread at least this much”.
- Front C rows 18–26: all `mult ≤ k` statements are about the multiplicity of a **directed arc in a window of a theta/frame subgraph**, under an explicit frame (`hdeg_u`, `hdeg_v`, chain injectivity, disjointness). They are not a statement about the highway conjecture.
- Front B row 13: `2 ∣ P` is proved **for drift `(2,−2)`** in the `layer = 0` setting. Do not generalise to arbitrary drift in prose.
- Front A rows 1–8: the block model is the round-213–219 encoded model; `A219Parity` explicitly states that *spatial (rank-order) feasibility of a block is not part of that file*.

---

## 4. Flagged issues (ordered by severity)

**4-1. `persist-bprime/Round66Primitive44.lean` fails `-DwarningAsError=true`.**
`round66_primitive44_lean.txt` line 1: `error: This simp argument is unused: Nat.add_mod` at `65:14`. Under the project's mandated `-DwarningAsError=true` this module does **not** compile, which is why it has no `.olean`. Its axiom audit still printed (Lean continues after errors), so its 11 declarations are `[K]`-clean but **not artifact-shippable**. It is anyway superseded by `BP66Witness44.lean` (self-contained, 46 declarations, olean present, same mathematical content plus the return-structure census). **Fix:** delete `Nat.add_mod` from the `simp` list (one-line change) — or drop the module and cite `BP66Witness44` only. Recommended: fix it, because the module name is cited in the B′ round notes.

**4-2. Eight modules have no retained `.olean`.**
`A212BalancedCertificate`, `A213OccurrenceBridge`, `A215HierarchicalCertificate`, `A216ForcedTight`, `A218RealRankOrder` (Front A, 14 declarations) and `Round65Core`, `Round65Covering`, `Round66Primitive44` (Front B′, 26 declarations). Cause for A212/A213: the recorded `lean.exe` invocation omits `-o`, so no `.olean` was ever written. They are *log-verified* (exit 0 + axiom audit) but an artifact reviewer cannot load them. **Fix:** rebuild with explicit `-o` into a per-front `olean-extra/`, add to the manifest. Cost: minutes.

**4-3. `scratch-codex/` is git-ignored; nothing here is version-controlled or timestamped.**
`.gitignore:7` excludes the entire tree; `git ls-files scratch-codex` = 0; HEAD is `5eccbf9` (2026-11-28). No `research/*.md` or `drafts/*.md` file mentions any Dec 7–8 module name. There is **no public, citable artifact and no dated evidence trail** for 496 declarations produced in the last 48 hours.

**4-4. No single audit root.**
Axiom audits exist as 15 per-round logs in 5 different formats (`A*.compile.txt`, `r*_axioms.log`, `r*_axioms.txt`, plus prose tables in `*_report.md`). There is no `Audit.lean` importing all 52 modules, so the claim “1,223 declarations, all `[K]`” is currently assembled by hand. An artifact reviewer will ask for one command and one log.

**4-5. Counting rule must be stated, or counts will not reproduce.**
§2.4 counts top-level `theorem` / `lemma` declarations parsed from the comment-stripped source. `example` blocks, `private` helpers inside `section`s and `#check`/`#print` lines are excluded, and generated leaves are counted but reported separately (365 in `Round63Core`). A round note that counts differently (e.g. by `#print axioms` lines, which is what the audit logs report) will disagree by a few per module. Always regenerate a quoted number from the current file with the §0 script, never from a round note.

**4-6. Two of the five fronts have no written report.**
Front A (A219–A221) and Front B (S46–S47) have excellent in-file `/-!` headers but **no `*_report.md` equivalent** to `r68_chord_report.md`, `r70_escape_report.md`, `r34_q1_report.md`, `r33_pot_report.md`. Front B′ has `bp66_*` data files but no report. The preprint's Front A/B/B′ subsections must be written from the `.lean` headers — do not assume a prose source exists.

**4-7. `-M` limits differ per front.**
Front B′ and Front C logs use `-M1536` while `S45` was built with `-M3072`; `Round63Core.olean` is 5.9 MB and `Round64` 2.3 MB. A clean-room rebuild must reproduce the per-module limits, or it will OOM/time out and falsely look like a regression. Record the per-module flags in the manifest.

**Nothing in 4-1 … 4-7 requires new mathematics.** The trust base is clean; every issue is packaging.

---

## 5. 72-Hour Preprint & Zenodo Timestamp Plan

**Objective:** a rock-solid v1 preprint (8–12 pp) plus a DOI'd, independently rebuildable Lean 4 artifact, published before any of the five fronts can be scooped. **Priority order is deliberate: timestamp first, polish second.** Nothing below requires a new theorem.

### What is actually at risk of being scooped (be honest about this)

| Result | Scoop risk | Why |
| :--- | :--- | :--- |
| Front D: `a+2b ≤ H` for Case II, sharp at `a = 3b` (R33–R35) | **High** | Self-contained, statable in three lines, follows the obvious potential-function idea; anyone formalising drift bounds will hit it. |
| Front C: `r(used) ≤ 2 ⟹ mult ≤ 3`, no `hstart` (R62–R70) | **High** | Clean graph-theoretic statement about Langton orbits; a strong combinatorialist could state it independently. |
| Front B: layer normal form + `2 ∣ P` (S46–S47) | Medium | Requires the campaign's vocabulary, but the normal form is “the” thing to try. |
| Front A: `classMult_quad_bound` (A219–A221) | Medium | Novel object; low chance of independent discovery, high citation value. |
| Front B′: 44-event primitive witness | Low | Model-specific; useful as a counterexample to a published route, so cite it. |
| Main library (single-black, 104 highway, 4 characterisations) | Already disclosed | Ke 2026-10-26 covers one cell; the rest is in the Dec 7 outline and must ship with this artifact. |

### T+0 → T+6 h — Freeze and get a dated, citable commit (highest value)

1. Create a **tracked** directory (not under `scratch-codex/`): `artifact/persist/{a,b,bprime,c,d}/`, and copy the 52 content modules, the 44 `.olean`s, the 15 axiom logs and the report `.md`s into it. Do **not** edit sources during the copy.
2. `git checkout -b paper/persist-v1`, commit as `artifact(persist): 1,223 kernel-checked declarations, 2026-12-08`, tag `persist-2026-12-08`.
3. Emit `artifact/persist/MANIFEST.json`: `sha256` + bytes + line count for each `.lean` and `.olean`, plus `lean-toolchain` (`leanprover/lean4:v4.36.0`), the per-module `-M`/`-D` flags, and the 8 external import names.
4. **Start arXiv endorsement now** (math.LO primary, cs.LO cross-list). It is the long pole; Zenodo does not require it.

*Exit criterion:* `git show persist-2026-12-08 --stat` lists ≥ 96 files; a commit SHA exists that is not reproducible-by-another-party only because it is unpublished.

> **Coordination warning (observed during this audit).** Other agent threads were actively writing to `scratch-codex/sat-c2c/`, `sat-m1/`, `daytona-jobs/`, `cuda-ant/` between 19:16 and 19:30 while this scan ran. The five front directories were stable (`S47Sum` last touched 19:02, before the scan), so the counts here are current — but a T+0 freeze must be declared to every thread, or the artifact directory will move under the packager. Freeze the five front directories only; the SAT/GPU threads are outside this registry.

### T+6 → T+14 h — One audit root, zero warnings

5. Generate `Audit/All.lean`: 1,223 `#print axioms` lines, grouped by front, header comment giving the count. Run once with all five dirs plus `.lake/build/lib/lean` on `LEAN_PATH`; archive `Audit/All.log`.
6. Assert in a script: `grep -c sorryAx Audit/All.log == 0`, `grep -c "ofReduceBool\|trustCompiler" == 0`, and declaration count `== 1223`. This single log replaces the 15 per-round logs as the artifact's headline evidence (keep the 15 as provenance).
7. Fix §4-1 (`Round66Primitive44` unused `simp` arg) and §4-2 (rebuild 8 missing `.olean`s with explicit `-o`). Re-run the audit; 52/52 modules, 0 warnings, same 1,223 count.
8. Re-run the §0 token scan over `artifact/persist` and paste its output into `Audit/README.md`.

*Exit criterion:* one command, one log, 52/52 exit 0, `sorryAx` count 0.

### T+14 → T+24 h — Clean-room rebuild (the claim that decides artifact acceptance)

9. Write `rebuild.ps1` / `rebuild.sh`: build the 6 external first-party modules first (`lake env lean`-style targeted builds only — **never** `lake build SingleBlackEarly`/`SingleBlackFull`), then the 52 content modules in import order with their recorded limits, `-DwarningAsError=true`.
10. Run it on the second machine (Windows **and** Linux if available). Record wall-clock and peak memory per front; Front D and Front C are the expensive ones (7,900 + 5,743 lines with big `decide +kernel` tables).
11. Compare `sha256` of the rebuilt `.olean`s. Lean `.olean`s are not bit-reproducible across paths; instead assert **declaration-level** equality by re-running `Audit/All.lean` and diffing the sorted `#print axioms` output — document this explicitly, so a reviewer does not read a hash mismatch as a defect.

*Exit criterion:* two machines, identical 1,223-line axiom log, 0 warnings.

### T+24 → T+48 h — Preprint v1 (workshop length; do not attempt JAR length yet)

12. Draft 8–12 pp with this skeleton (reuse outline §0.2 only for the abstract's main-library half; the five fronts need **new** prose):
    - **§1** What is proved where: the 5-front table of §2.1 of this registry, verbatim.
    - **§2** Trust ledger: `[K]` only; the axiom set; the token-scan and audit-log method; state plainly that no `[N]`/`[S]` result is added by these fronts.
    - **§3 Front D** — exact level-depth bounds for Case II oblique drift, with the sharp `a = 3b` boundary (rows 27–30) and the generic potential lemma. Frame as *necessary conditions on consistent words*.
    - **§4 Front C** — the theta rank gate: `r ≤ 2 ⟹ mult ≤ 3` without `hstart`; demand-bit interlacing; the `N+2` horizon and why it is sharp (rows 18–26).
    - **§5 Front B / B′** — layer normal form, `P = 2Σu`, `2 ∣ P`, `b+c ≤ P/2`; the 44-event primitive witness (rows 9–17).
    - **§6 Front A** — parity dichotomy, spin symmetry, `4·classMult ≤ P²+P+4` (rows 1–8).
    - **§7** Related work & priority: Ke 2026-10-26 (single black cell — **re-certification, not first proof**), Jillhewar (necessary conditions, `P ≤ 48` Java), Etse MFCS 2026. Restate the outline's §2.4 two-column “new here / re-certified here” table.
    - **§8** Non-claims: the general highway conjecture is open; Fronts A–D prove *necessary* conditions; no `[K]` statement here implies `ConsistentWordsAreStandard`.
13. Post the PDF to **Zenodo** immediately as a *preprint* (instant DOI, no endorsement). Then submit to arXiv with the same PDF. **Do not wait for arXiv to mint the DOI — that is the whole point of the plan.**

*Exit criterion:* a Zenodo DOI whose record date is ≤ T+48 h.

### T+48 → T+62 h — Artifact DOI

14. `tar.gz` `artifact/persist` (52 `.lean` + 52 `.olean` + `MANIFEST.json` + `Audit/` + the 8 external `.olean`s + `lean-toolchain`). Target <100 MB; current `.olean` payload is 35.35 MB, so this is comfortable.
15. Deposit on Zenodo as *Software*, `isSupplementTo` the preprint DOI. Record: commit SHA, tag, Zenodo DOI, `all-versions` DOI.
16. Put the artifact DOI and the exact `rebuild.ps1` invocation in the preprint's §2. Re-upload the preprint (new version DOI) only if the artifact DOI was not known at T+48.

### T+62 → T+72 h — Priority hygiene

17. Add a `PRIORITY.md` to the tagged commit listing, with dates and module names, exactly which statements this artifact claims (rows 1–30 of §3) and which it explicitly does **not** (single-black-cell priority → Ke; `P ≤ 48` → Jillhewar; highway conjecture → open).
18. Send Ke a short, factual note: independent second proof of the one-black-cell theorem, strictly smaller trust base (`propext`, `Classical.choice`, `Quot.sound`; `decide +kernel` throughout), per-cell certificate soundness theorems. This costs 10 minutes and removes the only realistic dispute.
19. Post a short announcement (repo README + one mailing list / forum post) pointing at the Zenodo preprint and artifact DOIs, naming the four headline statements (Case II depth bound, rank gate, `2 ∣ P`, class-multiplicity bound). Announcement ≠ paper; it exists purely to date the claim.
20. **Freeze.** After T+48 no mathematical edits — typo and DOI fixes only. A frozen, imperfect v1 beats a scooped perfect v2.

### Minimal cleanup: the checklist, in one place

| # | Item | Effort | Blocking? |
| --: | :--- | :--- | :--- |
| 1 | Copy 52 modules + 44 `.olean`s out of the git-ignored `scratch-codex/` into `artifact/persist/`, commit, tag | 1 h | **Yes — nothing else matters without it** |
| 2 | Single `Audit/All.lean` (1,223 `#print axioms`) + one log | 2 h | Yes |
| 3 | Fix `Round66Primitive44.lean:65` unused `simp` arg | 5 min | Yes (`-DwarningAsError=true`) |
| 4 | Rebuild 8 missing `.olean`s with explicit `-o` | 30 min | Yes (8 modules unloadable) |
| 5 | `MANIFEST.json` (sha256 + toolchain + per-module flags) | 1 h | Yes |
| 6 | Clean-room rebuild on a second machine + declaration-level diff | 3 h | Recommended |
| 7 | Write Front A / B / B′ prose sections from `.lean` headers (§4-6) | 6 h | Yes (no report exists) |
| 8 | `PRIORITY.md` + Ke note | 1 h | Recommended |
| 9 | Zenodo preprint DOI ≤ T+48 h, artifact DOI ≤ T+62 h | 2 h | Yes |

---

## 6. Non-claims to carry into every caption

1. The highway conjecture is **open**. Nothing above proves `ConsistentWordsAreStandard`, `PeriodicIsStandard`, `Ballistic` or `HighwayConjecture`.
2. Front D's bounds are **necessary conditions on level depth for consistent words**. “Depth `H` is impossible” is a statement about `H`, not about the existence of the word.
3. Front C's `mult ≤ 3` is **an arc-multiplicity bound in a finite window on a theta/frame subgraph**, not a period or drift statement.
4. Front B's `2 ∣ P` is proved for drift `(2,−2)` in the `layer = 0` setting only.
5. Front A's block model (`A219Parity`) is **combinatorial only**; spatial rank-order feasibility is out of scope of that module.
6. `[N]` (5,481 native axioms) and `[S]` (bounded-box CaDiCaL) are untouched by these rounds and must remain in their own sections with their own trust labels.
7. `[K]` here means `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}` **with `decide +kernel` leaf computations**, i.e. the kernel evaluator is in the trust base but the compiler is not. Say “kernel-checked”, never “verified” bare.

---

## 7. Method notes (for the artifact appendix)

- **Why per-module counts differ from round notes.** Round notes quote theorem counts for the module as written on that day; `Structural31.lean` and `Round69NonTheta.lean` were edited after their reports. §2.4 is generated from the files as they stand at 2026-12-08 19:10 and supersedes any note.
- **`.olean` freshness.** Every retained `.olean` is newer than its `.lean` (`mtime` comparison, 44/44). `persist-c/r69_rank_*.olean` were rebuilt at 18:18 from sources edited at 00:05–00:21, which is the expected superset build, not a stale artifact.
- **Frozen modules.** `Structural32.olean` (12-04 20:37) predates `Structural33Pot.lean`, so Front D's chain is `29 → 30 → 31 → 32 → 33Gap/33Pot → 34Q1/34Tables → 35A3B` with no rebuild of earlier links; a clean-room rebuild must respect that order.
- **`olean*` subdirectories in Front D** (`olean29/`, `olean30/`, `olean31/`, `olean32/`, `olean33/`, `olean34/`, `olean34t/`, `olean35a3b/`) are the load-bearing artifacts there; a naive `ls persist-d/*.olean` reports only one file and would understate the front by 197 declarations. This is exactly the kind of thing an artifact reviewer will trip over — flatten or document it.

---

*Generated 2026-12-08. Read-only audit; no repository file was modified. Only this file was written.*
