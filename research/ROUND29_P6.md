# Round 29 — Lane P6 (Front C): settle corridor boundary cell `N = 9`

## Deliverable

- **File**: `scratch-codex/persist-c/Round139RankOneRungNine.lean`
- **md5**: `dee5191586e754c99291ec61ca2ba5de`
- **Lines**: 856

## Hard gate

```
cd /root/langtonsant && LEAN_PATH=".../persist-c:.../persist-d" \
  /usr/local/bin/lean -M1536 -DwarningAsError=true \
  scratch-codex/persist-c/Round139RankOneRungNine.lean
```

- **EXIT = 0**
- **errors = 0**, **warnings = 0**

## Audit (`scripts/audit_print_coverage.py`)

- **printed / total = 63 / 63 = 100%** (headline family `r139` coverage 5/5)
- forbidden-token scan (comment/string-stripped): **0 hits**
- `def : Prop` = 1 (`r139_unicyclic_revisit_le_one_open`, the open obligation; NOT a theorem)
- `def : Nat` = 4 (`VofL`, `EofL`, `rofL`, `revofL`; computation helpers, NOT results)
- no `private theorem`; every helper is a public `theorem` with its own `#print axioms` row

## Axiom profile

- Symbolic theorems: `[propext, Classical.choice, Quot.sound]` (Round-62 baseline)
- `decide` leaves (`ch0_ok … ch31_ok`): `[propext]` only (pure kernel reduction)
- Inhabited witness `tb_N9_rank_one_witness`: **axiom-free**
- Zero `sorry`, `axiom`, `opaque`, `native_decide`, `Lean.ofReduceBool`, `unsafe`, `implemented_by`

## Result — `N = 9` is **excluded** (route B, third independent route)

Proved, by a complete exhaustive check over all 512 length-9 colour sequences
× 4 start directions (chunked into 32×16 `decide` leaves to respect `-M1536`):

- `r139_N9_cell_empty`: `rUsedUpTo s 9 ≤ 1 → revisitCount s 9 ≤ 1`
- `r139_N9_envelope`: `rUsedUpTo s 9 ≤ 1 → undMult s 9 u v ≤ 2`
- `r139_counterexample_N_ge_ten`: `¬ undMult s N u v ≤ 2 → rUsedUpTo s N ≤ 1 → 10 ≤ N`
- `r139_corridor_exact_shape`:
  `¬ undMult s N u v ≤ 2 → rUsedUpTo s N ≤ 1 → rUsedUpTo s N = 1 ∧ 2 ≤ revisitCount s N ∧ 10 ≤ N`

Completeness is justified as a theorem, not a materialised list, via three
proved bridges: (1) `pdFrom_colorSeqN` / `pdEnd_colorSeqN` (relative trajectory
determined by read colours), (2) `VofL_eq_VupTo` / `EofL_eq_EupTo` (counts are
the deduplicated relative position/arc lists), (3) `mem_allLists` +
`realizable_of_state` (every real board's colour sequence is enumerated and
realizable).  This is a **third** route, independent of the Round-87 density
bound and the Round-138 even-separation bound.

## Non-vacuity

- `tb_N9_rank_one_witness`: `rUsedUpTo tbBoard 9 = 1 ∧ revisitCount tbBoard 9 = 1`
  — the hypothesis of the `N = 9` statement is **inhabited**, so emptiness is
  not vacuous.

## Honest ceiling

- `rUsedUpTo ≤ 1` is a **finite-window** condition: every theorem here
  quantifies over a *specific* `N` (9, or an arbitrary `N` that the
  counterexample hypotheses pin down).  It does **not** claim anything about
  the global behaviour of `rUsedUpTo` as a function of `N`.
- The `N = 9` cell is empty, so the corridor is now
  `rUsedUpTo = 1 ∧ 2 ≤ revisitCount ∧ 10 ≤ N`; but this lane does **not**
  inhabit it (no such state is known at `N = 10` or beyond; search found none
  up to `N = 32`).
- **Single residual obligation** (bare `Prop`, labelled `-- UNPROVED OBLIGATION`):
  `r139_unicyclic_revisit_le_one_open := ∀ s N, rUsedUpTo s N = 1 → revisitCount s N ≤ 1`.
  If true, the corridor is empty for all `N` and the rank-1 envelope is
  unconditional; if false, the sharp bound is the first inhabited `N ≥ 10`.
