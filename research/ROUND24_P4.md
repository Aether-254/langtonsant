# ROUND24 P4 — B146 Port-Voltage Window Induction

## Artifact
- `scratch-codex/persist-bprime/B146PortVoltageWindowInduction.lean` (namespace `LangtonsAnt.B146`)
- md5(`.lean`) = `fa899e50602b9c1a26e306b41a6efa6b`
- Prerequisite: B144 had no `.olean`, so it was built first with the same command (EXIT=0).

## Command (exact)
```
LEAN_PATH=/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d  cd scratch-codex/persist-bprime && /usr/local/bin/lean -M1536 -DwarningAsError=true -o B146PortVoltageWindowInduction.olean B146PortVoltageWindowInduction.lean
```
- EXIT = 0
- WALL ≈ 7.8 s
- No warnings, no errors.

## Axiom audit (`#print axioms`)
All headline theorems depend only on `{propext, Classical.choice, Quot.sound}`;
`b146_full_lower_bound_open_unfold` depends on no axioms.
- `window_step` : [propext, Quot.sound]
- `b146_window_induction` : [propext, Quot.sound]
- `b146_std_window_k3`, `k5`, `b146_std_highway_unbounded`,
  `b146_induction_needs_legality`, and all non-vacuity witnesses :
  [propext, Classical.choice, Quot.sound]
- `b146_full_lower_bound_open_unfold` : (no axioms)
Axiom-free count (zero dependency): **1**. No `sorry/axiom/opaque/native_decide`.

## Proved (kernel-closed, with non-vacuity witnesses)
1. `window_step`: `windowHolds w n len b → pvUpTo w (n+len+1) ≤ b → windowHolds w n (len+1) b`.
   Arithmetic split into `window_split` / `window_step_ge_bound` / `window_step_eq_of_bounds` (small `omega` each).
2. `b146_window_induction`: `windowHolds w n j b → (∀ t < k, pvUpTo w (n+j+t+1) ≤ b) → windowHolds w n (j+k) b`.
3. `b146_std_window_k3` = `windowHolds stdHighwaySE 7 3 4` (window `[7,10]`); witness `(stdHighwaySE,7,4)`.
4. `b146_std_window_k5` = `windowHolds stdHighwaySE 7 5 4` (window `[7,12]`); witness `(stdHighwaySE,7,4)`.
5. `b146_std_highway_unbounded`: `∀ N, 7 ≤ N → pvUpTo stdHighwaySE N = 4` (finite window → every horizon).
6. `b146_induction_needs_legality`: `windowHolds stdHighwaySE 0 0 0 ∧ ¬ windowHolds stdHighwaySE 0 1 0`
   (counterexample: count 0 at horizon 0, count 1 at horizon 1).
7. Non-vacuity witnesses: `b146_window_step_nonvacuous`, `b146_std_window_k3_nonvacuous`,
   `b146_std_window_k5_nonvacuous`, `b146_std_highway_unbounded_nonvacuous`.

## Declared OPEN (not proved)
```
b146_full_lower_bound_open : Prop :=
  ∀ m P w, ConsistentWord P w → wordDrift P w = diagDrift m → 0 < m →
    turnVoltage P w .north ≠ lowerMidpoint m P w ∧
    turnVoltage P w .north ≠ upperMidpoint m P w →
    2 ≤ tailVoltageSlack m P w
```
(residue-free strengthening of BP141's `b141_slack_master`; stated, not claimed.)
