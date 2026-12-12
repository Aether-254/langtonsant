LANE=P7 FILE=CaseI92SeventeenthFamilyWitness.lean: lines=166 wall=~0.8s prints/total=9/9 axiom_rows=9 EXIT=0 md5=d292fdd7c1393b3c1b6b7ef5522e2f7e

# ROUND28 P7 -- kernel witness for `case91_E_b1_r1` non-vacuity

## Deliverable
- New file: `scratch-codex/persist-d/CaseI92SeventeenthFamilyWitness.lean` (166 lines).
- Import-only against the Lead-gated artifacts; **no edits** to
  `CaseI91SeventeenthFamilyClasses.lean` / `CaseI91bSeventeenthFamilyClassesTail.lean`.
- 9 theorems, 9 `#print axioms` rows, prints == total. `EXIT=0`, 0 error lines,
  0 warning lines, log stable across re-runs, md5 stable.
- Zero `sorryAx`, zero custom `axiom`, zero `native_decide`, zero
  `Lean.ofReduceBool`, zero `unsafe`/`implemented_by`, zero `def : Prop`.

## Round-27 prose witness: CONFIRMED (not wrong)
`(t, L, c) = (4, 35, false)` does satisfy `case91_E_b1_r1`'s hypotheses.  I read
the source (line 106), not the prose, and the prose matches the kernel check.

Concrete reductions at the witness:
- `a86 4 = 35`, `b86 4 = 31`, `m86 4 = 0`, `cap86 4 = 97`, `k86 4 35 = 1`
- `L - 1*(8*t-1) = 35 - 31 = 4`
- `succPQ 35 31 (35, .east) false = (4, .south)`  (so `.1 = 4`, `.2 = .south`)

## Actual hypothesis bundle of `case91_E_b1_r1` (read, not assumed)
```
(ht   : 4 ≤ t)
(hk   : k86 t L = 1)
(h1   : t ≤ L - 1 * (8 * t - 1))
(h2   : L - 1 * (8 * t - 1) ≤ m86 t + 1 + 1 * t)
(h3   : (L - 1 * (8 * t - 1) + 1 * t) % 2 = 0)
(hleg : 0 ≤ (succPQ (a86 t) (b86 t) (L, .east) c).1
      ∧ (succPQ (a86 t) (b86 t) (L, .east) c).1 ≤ cap86 t)
```
Instantiated at `(t, L, c) = (4, 35, false)`:
```
(4 ≤ 4)
(k86 4 35 = 1)
(4 ≤ 35 - 1*(8*4 - 1))
(35 - 1*(8*4 - 1) ≤ m86 4 + 1 + 1*4)
((35 - 1*(8*4 - 1) + 1*4) % 2 = 0)
(0 ≤ (succPQ 35 31 (35, .east) false).1
 ∧ (succPQ 35 31 (35, .east) false).1 ≤ cap86 4)
```

## Theorems shipped
| theorem | type | axioms |
|---|---|---|
| `case92_E_b1_r1_ht` | `4 ≤ 4` (Int) | `[]` |
| `case92_E_b1_r1_hk` | `k86 4 35 = 1` | `[]` |
| `case92_E_b1_r1_h1` | `4 ≤ 35 - 1*(8*4-1)` | `[]` |
| `case92_E_b1_r1_h2` | `35 - 1*(8*4-1) ≤ m86 4 + 1 + 4` | `[]` |
| `case92_E_b1_r1_h3` | `(35 - 1*(8*4-1) + 4) % 2 = 0` | `[]` |
| `case92_E_b1_r1_hleg` | legality of successor `.1` in `[0, cap86 4]` | `[]` |
| `case92_E_b1_r1_concl` | `pred90`-membership ∧ `phi86` advance at witness | `[propext, Classical.choice, Quot.sound]` |
| `case92_E_b1_r1_inhabited` | `∃ t L c, t=4 ∧ L=35 ∧ c=false ∧ <bundle>` | `[]` |
| `case92_E_b1_r1_class_witness` | `∃ t L c, <conclusion of case91_E_b1_r1>` | `[propext, Classical.choice, Quot.sound]` |

All six hypothesis lemmas and `case92_E_b1_r1_inhabited` are **axiom-free**
(`decide` = kernel reduction, `of_decide_eq_true`; no `Lean.ofReduceBool`).

`case92_E_b1_r1_concl` and `case92_E_b1_r1_class_witness` apply the imported
Lead theorem `case91_E_b1_r1`, so they inherit its `[propext, Classical.choice,
Quot.sound]` profile.  **`Classical.choice` does show up there**; it is not
hidden.  It comes from the imported theorem, not from this file's own reasoning.

## Neighbours read (not witnessed)
`case91_E_b1_r2` (line 159) and `case91_E_b1_r3` (line 212) are the same shape
with `2*t` / `3*t` replacing the `1*t` bounds-and-parity term.  Left unwitnessed
per "one file, one purpose".

## What is NOT claimed
- This does **not** close any `pred90` atomic class; it only proves the
  hypothesis bundle and the conclusion of `case91_E_b1_r1` are realized at one
  concrete point.
- It does **not** prove the three assembly obligations (`case91_step_open` etc.);
  those remain OPEN.
- It does **not** prove `cap86 t = 25t - 3 + m86 t` is the true cap (still
  BFS-derived, not kernel-proved).
- It does **not** prove non-vacuity of the other 70 `case91_*` classes; their
  reachability still rests on the round-27 external census, now with this one
  class upgraded from prose to a kernel term.
