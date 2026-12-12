LANE=P6 FILE=Round138RankOneEvenSeparationGate.lean

# Round 138 (Lane P6) — Rank-1 Even-Separation Gate

## Result summary

- **File**: `scratch-codex/persist-c/Round138RankOneEvenSeparationGate.lean`
- **Lines**: 451
- **Wall**: ~1.2 s (1155 ms)
- **`#print axioms` count**: 15 prints for 15 theorems (prints/total = **15/15**)
- **Axiom rows**:
  - 10 symbolic theorems depend on the Round-62 baseline `{propext, Classical.choice, Quot.sound}` (inherited through Round 82/86/87 machinery, no `sorryAx`).
  - 5 witnesses depend on no axioms (`[]`, pure kernel reduction).
- **Log audit**: `EXIT=0`, `0` errors, `0` occurrences of `sorryAx` / `native_decide` / `Lean.ofReduceBool` / `unsafe` / custom `axiom`.
- **md5 (stable across two final runs)**:
  - `.olean` = `9bc8fa958e4139169d374fee6a30e4c5`
  - `.lean.log` = `958d0e851446ea49494a7cda93943d3b`
  - `.lean` = `c2230479200d46c5c97b1ed9d08189fc`

## Commission priorities, item by item

### 1. Real gate direction

The *true* direction is exactly

    ∀ s N, rUsedUpTo s N = 1 → (∃ u v, EvenSep s N u v) → revisitCount s N ≤ 1

(`rankOne ∧ evenSep → revisit ≤ 1`, i.e. "at rank 1 an even-separated repeat
forces at most one revisit").  **This direction is not provable on its own: it is
exactly equivalent to the open Round-137 residual** — see item 2.  The *other*
direction (`evenSep → ¬ unicyclicRevisitAtMostOne`) is **false** and is refuted by
the explicit witness `evenSep_not_refutes_unicyclic` (a rank-1 unicyclic window
that does exhibit even separation, so even separation does not refute
unicyclicity).

Supporting (fully proved) building blocks:

- `two_le_mult_iff_exists_two_occ` : `2 ≤ mult s N e ↔ ∃ t1 t2, t1 < t2 ∧ t2 < N ∧ arcAt s t1 = e ∧ arcAt s t2 = e`
- `evenSep_iff_two_le_undMult` : `EvenSep s N u v ↔ 2 ≤ undMult s N u v`
- `revisit_ge_one_iff_exists_repeat` : `1 ≤ revisitCount s N ↔ ∃ e, 2 ≤ mult s N e`
- `revisit_ge_one_iff_exists_evenSep` : `1 ≤ revisitCount s N ↔ ∃ u v, EvenSep s N u v`

### 2. Precise equivalence with the open gate

Proved as `evenSep_productive_direction_iff_residual`:

    (∀ s N, rUsedUpTo s N = 1 → (∃ u v, EvenSep s N u v) → revisitCount s N ≤ 1)
      ↔  LangtonsAnt.Round137.r137_unicyclic_revisit_le_one_open

**Residual condition (named, bare `def : Prop`, never asserted)**:
`LangtonsAnt.Round137.r137_unicyclic_revisit_le_one_open`
(`rUsedUpTo s N = 1 → revisitCount s N ≤ 1`).

Per-edge residual (also named, bare predicate): `ThirdTraversal s N u v := 3 ≤ undMult s N u v`,
giving the per-edge decomposition:

- `not_gate_iff_evenSep_and_third` : `¬ undMult s N u v ≤ 2 ↔ EvenSep s N u v ∧ ThirdTraversal s N u v`
- `gate_iff_not_evenSep_or_not_third` : `undMult s N u v ≤ 2 ↔ ¬ EvenSep s N u v ∨ ¬ ThirdTraversal s N u v`

### 3. New necessary condition (corridor changed: **YES**)

Two proofs sharpen the corridor from `8 ≤ N` to `9 ≤ N`:

- `r138_rank_one_counterexample_obstruction_N_ge_nine` : from `¬ undMult ≤ 2` and
  `rUsedUpTo ≤ 1` (via Round-87 `4 * undMult ≤ N + 3` and `3 ≤ undMult`).
- `r138_counterexample_N_ge_nine_via_even_sep` : from three same-arc occurrences
  with pairwise even `≥ 4` gaps (Round-82 `arc_return_gap_even`).

The counterexample corridor therefore changes from
`rUsedUpTo = 1 ∧ 2 ≤ revisitCount ∧ 8 ≤ N` to **`rUsedUpTo = 1 ∧ 2 ≤ revisitCount ∧ 9 ≤ N`**
(the `N = 8` cell is eliminated).

### 4. Non-vacuity

All are `[]`-axiom `decide` witnesses:

- `blank_rank_zero_witness` : `∃ s N u v, rUsedUpTo s N = 0 ∧ undMult s N u v = 1` (rank-0 bound `1`).
- `tb_rank_one_witness` : `∃ s N u v, rUsedUpTo s N = 1 ∧ undMult s N u v = 2` (rank-1 bound `2`).
- `blank_evenSep_witness` and `tb_evenSep_witness_9` : inhabit `EvenSep`.
- `evenSep_not_refutes_unicyclic` : refutes the false direction.

## Trust boundary

Imports `Round137RankUsedWordDescent` only.  No `sorry`, no `axiom`, no `opaque`,
no `native_decide`, no `Lean.ofReduceBool`, no `implemented_by`, no `unsafe`.
`def : Prop`-valued declarations counted separately: **2** local
(`EvenSep`, `ThirdTraversal`) plus **1** referenced open residual
(`r137_unicyclic_revisit_le_one_open`, defined in Round 137).

## Corridor status

**YES — the corridor changed.** The necessary condition `8 ≤ N` recorded by
Rounds 136/137 is now strengthened to `9 ≤ N`. The open gate
`r137_unicyclic_revisit_le_one_open` itself is unchanged and remains a bare,
unasserted `Prop`.
