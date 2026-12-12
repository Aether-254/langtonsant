# ROUND 24 — lane P6 (Round 134, Front C finite-window rank cap)

## Deliverables
- `scratch-codex/persist-c/Round134RankThreeFiniteWindowBound.lean` (namespace `LangtonsAnt.Round134`)
- md5: `7f64d17b5a89104720bea89592f53867`

## Build
```
LEAN_PATH=/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d  cd /root/langtonsant/scratch-codex/persist-c && /usr/local/bin/lean -M1536 -DwarningAsError=true -o Round134RankThreeFiniteWindowBound.olean Round134RankThreeFiniteWindowBound.lean
```
- EXIT = `0`
- wall ≈ `5.3 s`
- prints: 28 `#print axioms` lines (audit duplicated once; all clean, no warnings, `-DwarningAsError=true` did not fire)

## Axioms
- All axioms ⊆ `{propext, Classical.choice, Quot.sound}` (the established Round-62 baseline). No `sorry`/`axiom`/`opaque`/`native_decide`/`Lean.ofReduceBool`/`implemented_by`/`unsafe`. No Mathlib.
- **Axiom-free count: 9 of 14 declarations** — `undMult_round126_eq`, `r134_finwindow_iff_rankcap`, `r134_finwindow_antimono`, `r134_rank_window_table`, `r134_window_monotone`, `r134_boundary_flip`, `r134_witness_tight`, `r134_rank_one_inhabitant`, `r134_rank_two_inhabitant`. The other 5 (finite-window caps, peak table, pointwise cap, master) inherit `{propext, Classical.choice, Quot.sound}` via the imported horizon-bound machinery.

## What was closed (finite ranges certified as THEOREMS, not `Prop` markers)
1. **Rank-1 cap-3, finite window** — `r134_rank_one_cap_three_finite_window : r134_FinWindowRankCapThree 1 12`:
   `∀ s N u v, N ≤ 12 → rUsedUpTo s N ≤ 1 → undMult s N u v ≤ 3`. Range certified: horizon `N ∈ [0, 12]`, **all** states.
2. **Rank-2 cap-3, finite window** — `r134_rank_two_cap_three_finite_window : r134_FinWindowRankCapThree 2 12`. Same range `[0, 12]`, all states.
3. **Board-specific bounded table** — `r134_tbBoard_rank12_cap_three`: on `tbBoard` over `N ∈ [8, 14]` (rank-1 window `[8,12]` ∪ rank-2 window `[13,14]`), pointwise `∀ u v, undMult tbBoard N u v ≤ 3`, via `decide` on the 7-horizon peak table.

## Monotonicity
- `r134_window_monotone`: cap on `[0, K]` ⟹ cap on `[0, K−1]` (**restriction direction holds**).
- Converse (extend by one horizon) is **false**, concretely: `r134_boundary_flip` — `cex3` has rank 3 / `undMult = 3` at `N = 21`, then rank 3 / `undMult = 4` at `N = 22`.

## Non-vacuity (all kernel-proved)
- `r134_witness_tight`: `rUsedUpTo cex3 22 = 3 ∧ undMult cex3 22 (1,0)(1,1) = 4` (rank-3 object where cap 3 is broken/tight).
- `r134_rank_one_inhabitant`: `tbBoard` at `N = 12`, rank 1, `undMult {(2,0),(3,0)} = 2`.
- `r134_rank_two_inhabitant`: `blank` at `N = 9`, rank 2, `undMult {(0,0),(-1,0)} = 2`.

## Remaining open (bare `Prop`s, NOT claimed)
- `r134_rank_one_open := RankCapThree 1` (universal, horizon-free) — OPEN.
- `r134_rank_two_open := RankCapThree 2` (universal) — OPEN.
- `r134_rank_three_open := RankCapThree 1 ∧ RankCapThree 2` — the two open rungs. (`RankCapThree 0` true; `RankCapThree 3`+ false via `cex3`; re-exported `r133_rank_cap_ledger`.)
