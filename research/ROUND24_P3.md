# ROUND24 P3 — B145 Even-Midpoint Layer-Balance Reduction

## Deliverable
- `scratch-codex/persist-bprime/B145EvenMidpointLayerBalanceReduction.lean`
- md5 (.lean) : `9c0d1c106b0defaaa6723da9b6c3b4e8`
- md5 (.olean): `c12a540439d12ef217a6ddfe6c37c948`

## Compile (exact command)
```
LEAN_PATH=/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d \
cd scratch-codex/persist-bprime && /usr/local/bin/lean -M1536 -DwarningAsError=true \
  -o B145EvenMidpointLayerBalanceReduction.olean B145EvenMidpointLayerBalanceReduction.lean
```
- EXIT: **0**   wall: **~15.0 s**   stderr: empty (no warnings)

## Prints (`#print axioms`)
```
b145_layer_balance_iff_arc_count           : [propext, Quot.sound]
b145_layer_balance_iff_arc_count_consistent: [propext, Quot.sound]
b145_stdHighway_layer_balanced_at_zero     : [propext, Classical.choice, Quot.sound]
b145_stdHighway_not_layer_balanced         : [propext, Classical.choice, Quot.sound]
b145_stdHighway_genuine_refutation         : [propext, Classical.choice, Quot.sound]
b145_midpoint_system_layer_balance         : (no axioms)
b145_midpoint_system_witness               : (no axioms)
```
- 7 public theorems; **all** axiom-sets ⊆ {propext, Classical.choice, Quot.sound}.
- **2** depend on no axioms at all (pure `decide`).

## What was proved
1. `b145_layer_balance_iff_arc_count` (+ `_consistent`): on any closed-phase word,
   `EvenMidpointLayerBalance m P w ⟺ northCount = 2·leftCount .north + windingNumber + m/2`.
   One per-direction flux lemma + one small `omega` (5 vars), no big 8-count `omega`.
2. Non-vacuity:
   - **genuine word refutation** `b145_stdHighway_genuine_refutation`: `P=104, m=2`,
     `ConsistentWord ∧ wordDrift=diagDrift 2 ∧ m even ∧ ¬EvenMidpointLayerBalance`.
     (`lE=lN=11`, `m/2=1`.) Non-vacuous, unlike BP142 `no_midpoint_P8`.
   - **word predicate positive** `b145_stdHighway_layer_balanced_at_zero`: `P=104, m=0`,
     `ConsistentWord ∧ EvenMidpointLayerBalance 0`. (m=0 ≠ drift `(2,-2)`; NOT a midpoint word.)
   - **port-system positive** `b145_midpoint_system_witness`: `midpointSystem` `P=24, m=2`,
     valid, even, slack 0, `lE=lN+m/2`. **NOT a `Nat→Bool` word.**
3. `b145_midpoint_word_open : Prop` — general word-level statement; **OPEN** (docstring
   states a port-system witness is not a word witness).

## Scan (P values)
- Python `bp137_voltage_probe.is_consistent` (tree's `checkConsistentWord` mirror),
  exhaustive `2^P`: **0 consistent words for P = 2..22** (P=23/24 not finished).
- Genuine (kernel-proved) consistent word witness: **P = 104** (standard highway),
  used for both the m=2 refutation and the m=0 predicate-positive.
- Port-system witness: **P = 24** (not a word).
- Conclusion: the reduction's arithmetic is non-vacuous (m=0 word + m=2 word refutation),
  but the true even-midpoint **word** class remains open.
