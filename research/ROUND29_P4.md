# Round 29 — Lane P4 — B′ non-monotone port quantity

Deliverable: `scratch-codex/persist-bprime/BP143NonMonotonePortQuantity.lean`
md5 `8b0d5cd104f6a27571ca6ace470e06ff` (335 lines, stable across 3 gate runs).

## Result

**YES — a non-monotone, word-level port quantity with a tight two-sided bound
was produced.** `bp143_Q w N` (net signed port flux) is
`turnVoltageUpTo w N .north + … + .west`, which equals
`totalRight N w − totalLeft N w = N − 2·(#black in [0,N))` — the net
clockwise-turn surplus (its `·90°` is the net heading rotation after `N`
phases). It is refuted-monotone (`bp143_Q_not_monotone`), and it is bounded
tightly by `−N ≤ bp143_Q w N ≤ N`, both sides attained.

## Gate

```
cd /root/langtonsant && LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d" /usr/local/bin/lean -M1536 -DwarningAsError=true scratch-codex/persist-bprime/BP143NonMonotonePortQuantity.lean
```

`EXIT=0`, `wall≈1.00s`, 0 errors, 0 warnings, `printed/total = 16/16`,
0 `private theorem`, 0 `def : Prop`.

## Axiom rows (per theorem)

| theorem | axioms |
| :--- | :--- |
| `bp143_mono_count_no_strict_descent` | `[propext, Quot.sound]` |
| `bp143_pvUpTo_mono` | `[propext, Quot.sound]` |
| `bp143_pvUpTo_no_strict_descent` | `[propext, Quot.sound]` |
| `bp143_Q_eq_totalRight_sub_totalLeft` | `[propext, Quot.sound]` |
| `bp143_witness_vals` | `[]` |
| `bp143_Q_not_monotone` | `[propext, Quot.sound]` |
| `bp143_Q_has_strict_descent` | `[propext, Quot.sound]` |
| `bp143_Q_le_N` | `[propext, Quot.sound]` |
| `bp143_Q_ge_negN` | `[propext, Quot.sound]` |
| `bp143_Q_upper_tight` | `[]` |
| `bp143_Q_lower_tight` | `[]` |
| `bp143_bounds_tight` | `[propext, Quot.sound]` |
| `bp143_everActive_false_of_pvUpTo_zero` | `[propext, Quot.sound]` |
| `bp143_Q_ne_zero_implies_pvUpTo_pos` | `[propext, Quot.sound]` |
| `bp143_separation` | `[]` |
| `bp143_master` | `[propext, Quot.sound]` |

`[propext, Quot.sound]` is the `omega`/`List` reflection profile, identical to
B144/B149's structural theorems; no `sorryAx`, no `Classical.choice` anywhere
(the `decide` witnesses are fully `[]`).

## What is NOT proved (honest ceiling)

- `bp143_Q` is **definitional** (net turn census); its `±N` bound is the
  trivial `±1`-random-walk bound. **No `o(N)` sharper bound is claimed.**
- Nothing about `tailVoltageSlack`, `lowerMidpoint`/`upperMidpoint`, or any
  `ConsistentWord`/`diagDrift` highway theorem is touched.
- `bp143_Q_ne_zero_implies_pvUpTo_pos` is one-way; the converse
  (`pvUpTo ≥ 1 → bp143_Q ≠ 0`) is **false** (ports can cancel to net zero),
  and is not claimed.
- B′'s retired monotone-count route is **not** reopened; `bp143_pvUpTo_mono`
  is an explicit re-export of B144's `pvUpTo_mono`, not a new proof.
- No universal claim over "the vocabulary" of all word-level quantities is
  made; the positive finding is that **one** admissible non-monotone quantity
  exists, which makes the retirement rule's target inhabited rather than empty.

## Per-item check

1. Monotonicity of the retired quantity is a theorem: `bp143_pvUpTo_mono`
   (re-export) + `bp143_mono_count_no_strict_descent` (the "free consequence"
   meta-theorem) + `bp143_pvUpTo_no_strict_descent` (B149 re-derived).
2. `bp143_Q_not_monotone : ¬ ∀ w N, bp143_Q w N ≤ bp143_Q w (N+1)`, witness
   `bp143_witness_word` at `N=1` (`1 → 0`), decided.
3. Tight bound: `bp143_Q_le_N`, `bp143_Q_ge_negN`, attained by all-white /
   all-black words at `N=5` (`bp143_Q_upper_tight`, `bp143_Q_lower_tight`).
4. Connection to `pvUpTo`: inequality `bp143_Q_ne_zero_implies_pvUpTo_pos`
   and separation witness `bp143_separation` (monotone `pvUpTo` saturates
   identically at `4`; `bp143_Q` reads `4` vs `−4`).
