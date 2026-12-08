# Structural38Q5 — Front D R38 (infinite parametric `q = 5` tight potential bound)

## What is proved

For every integer `a` with `10 < a` and `gcd(a, 5) = 1` (equivalently
`a % 10 ∈ {1, 2, 3, 4, 6, 7, 8, 9}`), every `ConsistentWord` of oblique drift
`(5, -a)` has level depth at least the tight threshold `H_graph = 2a + delta(r)`:

| `r = a mod 10` | 1 | 2 | 3 | 4 | 6 | 7 | 8 | 9 |
|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|
| `delta(r)` | 2 | 4 | 0 | 0 | 4 | 3 | 3 | 3 |
| `H_graph` | 2a+2 | 2a+4 | 2a | 2a | 2a+4 | 2a+3 | 2a+3 | 2a+3 |
| boundary `H* = H_graph - 1` | 2a+1 | 2a+3 | 2a-1 | 2a-1 | 2a+3 | 2a+2 | 2a+2 | 2a+2 |

## Method

Generic Round-33 potential engine `no_drift_of_potential` + an **infinite
parametric** level-only potential `phi5 a L d = (X5 a L, Y5 a L)` on the
reachable state set at the boundary depth `H0 a = H*`.  `X5` depends only on
`L % 5` (with a single low/high split for `r ∈ {2, 4, 6, 8}`), and `Y5` is
forced by `a·X5 + 5·Y5 = L − H0 a` (exact integer division).  All closure and
recurrence facts are proved by `omega`; there is no finite lookup table, no
`decide` over a list, no `native_decide`, no Mathlib.

## Files

- `Structural38Q5A.lean` — definitions, reachable-set predicates, `H0`/`X5`/`Y5`
  lemmas, transition/closure/recurrence lemmas for `r ∈ {1,2,3,4,6}`.
  (Split off because the whole proof exceeds the `-M1536` kernel budget.)
- `Structural38Q5.lean` — residues `r ∈ {7,8,9}`, the bridge to the real
  trajectory, the per-residue boundary-depth impossibility lemmas
  `no_drift_q5_rN_of_depth`, the per-residue tight bounds `q5_depth_bound_rN`,
  and the final `q5_depth_bound`.
- `gen38.py` — generator (emits both files).
- `r38_q5_axioms.lean` / `r38_q5_axioms.txt` — `#print axioms` results.

## Compilation (exit 0)

```
LEAN_PATH="D:/langtonsant/.lake/build/lib/lean;D:/langtonsant/scratch-codex/persist-d;D:/langtonsant/scratch-codex/persist-d/olean29;D:/langtonsant/scratch-codex/persist-d/olean30;D:/langtonsant/scratch-codex/persist-d/olean31;D:/langtonsant/scratch-codex/persist-d/olean32" \
  D:/langtonsant/tools/lean-4.36.0-windows/bin/lean.exe -M1536 -DwarningAsError=true -o Structural38Q5A.olean Structural38Q5A.lean
```
exit 0

```
LEAN_PATH="D:/langtonsant/.lake/build/lib/lean;D:/langtonsant/scratch-codex/persist-d;D:/langtonsant/scratch-codex/persist-d/olean29;D:/langtonsant/scratch-codex/persist-d/olean30;D:/langtonsant/scratch-codex/persist-d/olean31;D:/langtonsant/scratch-codex/persist-d/olean32" \
  D:/langtonsant/tools/lean-4.36.0-windows/bin/lean.exe -M1536 -DwarningAsError=true -o Structural38Q5.olean Structural38Q5.lean
```
exit 0

(The olean29..olean32 directories carry the existing `Structural29..32` outputs;
`Structural33Pot.olean` is in `persist-d` itself.  The bare two-entry LEAN_PATH
fails to find `Structural32`, exactly as noted for R39.)

## #print axioms

All 17 main theorems (`q5_depth_bound`, `q5_depth_bound_rN`, `no_drift_q5_rN_of_depth`)
depend only on `[propext, Classical.choice, Quot.sound]` — the standard Lean
core axioms, identical to the existing `Structural33Pot`/`Structural34Q1` baseline.
**0 `sorry`, 0 user `axiom`, 0 `native_decide`.**
