# Langton's Ant Formalization Frontiers — Timestamped Release `v0.1-2026-12-08`

This artifact snapshots **40 compiled pure-kernel Lean 4 modules** (13,950 lines, **1024 `theorem`/`lemma` declarations**) across five orthogonal research fronts (**Fronts A, B, B′, C, D**) together with certified SAT/LRAT (`cake_lpr`), Cube-and-Conquer, and CUDA verification tooling.

## Trust Boundaries & Verification Status

- **Pure-Kernel Lean 4 (`[K]`)**: Every `.lean` module in `persist-a-width/`, `persist-b/`, `persist-bprime/`, `persist-c/`, and `persist-d/` compiled cleanly under Lean 4 (`-DwarningAsError=true`) with **0 `sorry`**, **0 custom `axiom`**, and **0 `native_decide`** (standard Lean kernel axioms `{propext, Classical.choice, Quot.sound}` at most; many modules are `Classical.choice`-free).
- **SAT / LRAT (`[S]` / `cake_lpr`)**: `tools/sat-m1/` implements CaDiCaL 3.1.0 `--lrat` + formally verified `cake_lpr` checking with explicit `box complete?` labeling (distinguishing complete-box diagonal-drift certificates such as `P = 38` from bounded-box exclusions).
- **Open Conjecture Discipline**: The general finite-initial-state Highway Conjecture remains open; all theorems here establish unconditional structural obstructions, parametric depth bounds, topological rank gates, and machine-checked witnesses.
- **Priority Note**: Independent single-white-board highway formalization by Ke (2026-10-26) is explicitly acknowledged in `docs/outline_2026_12_07.md`.

## Contents

- `persist-a-width/` — Front A: width/parity dichotomy, column-spin symmetry (`A221SpinSym.lean`), `n = 8` exhaustive survivor composition & zero-axiom kernel witnesses (`A222Survivors.lean`).
- `persist-b/` — Front B: diagonal `m = 3` layer-table structure (`S46Struct.lean`) and summation closure `P = 2 Σ u_ℓ`, `2 ∣ P`, `2(b+c) ≤ P` (`S47Sum.lean`).
- `persist-bprime/` — Front B′: port/voltage framework and pure-kernel primitive 44-event witness (`BP66Witness44.lean`).
- `persist-c/` — Front C: finite-window cycle-rank gate `r(used) ≤ 2 ⟹ mult ≤ 3` without start hypothesis (`Round70NoStart.lean`), forever-confined θ `mult = 0` (`Round70Escape.lean`), and forever-confined non-theta rank-2 (figure-8 & dumbbell) closure (`Round71NonThetaConfined.lean`).
- `persist-d/` — Front D: zero-exception unified Case II oblique-drift gap `a + 2b ≤ H` (`Structural35A3B.lean`), all Table 32.5 tight bounds (`Structural34Tables.lean`), and infinite parametric `q = 1` tight bound `2a - (a % 2) ≤ H` (`Structural34Q1.lean`).
- `docs/` — Paper outline (`outline_2026_12_07.md`) and full machine-audited theorem registry (`theorem_registry_2026_12_08.md`).
- `tools/` — Certified LRAT pipeline (`sat-m1/`), Cube-and-Conquer splitters (`sat-c2c/`), RTX 5090 CUDA two-black-cell explorer (`cuda-ant/`), and Front D/A wide scanners (`daytona-jobs/`).
- `SHA256SUMS.txt` — Cryptographic manifest of every file in this release.
