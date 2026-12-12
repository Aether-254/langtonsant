# ROUND24 P1 — S85LayerTablePeriodGapGeneral

**File**: `scratch-codex/persist-b/S85LayerTablePeriodGapGeneral.lean`
**md5**: `f647e8b3a5acdd07a389ebcdddc22213`

## Exact gate command (compile of the deliverable)

```
cd /root/langtonsant/scratch-codex/persist-b
LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d" \
  /usr/local/bin/lean -M1536 -DwarningAsError=true -o S85LayerTablePeriodGapGeneral.olean S85LayerTablePeriodGapGeneral.lean
```

- **EXIT**: `0`
- **Wall time**: ≈ 1.2 s (measured 1.18 s on the final gate run)
- **`#print axioms` count**: 12
- **Axiom-free (`does not depend on any axioms`) count**: 3 theorems
  (`s85_range_certificate`, `s85_range_arithmetic`, `s85_witness_arithmetic`)
  + 1 open `def` (`s85_period_law_open`, which is a `Prop`, not a proof).
- All other axiom sets ⊆ `{propext, Classical.choice, Quot.sound}`.

## What is proved

- `LayerTablePeriod P m := ∃ w, ConsistentWord P w ∧ wordDrift P w = diagDrift m`.
- `s85_period_ne_four` : `0 < m → ¬ LayerTablePeriod 4 m` (general, all `m`).
- `s85_period_ne_four_range` : `3 ≤ m → m ≤ 9 → ¬ LayerTablePeriod 4 m`, proved
  through the `decide` certificate `s85_range_certificate` + `s85_range_cert_sound`.
- `s85_period_six_impossible` : `0 < m → ¬ LayerTablePeriod 6 m`.
- `s85_period_six_no_words` : `checkNoWords 6 = true` (`decide +kernel`, all
  `2^6 = 64` words scanned; `s85_period_six_no_word` is its soundness reading).
- `s85_period_ge_six_witness` : `LayerTablePeriod 104 2 ∧ 6 ≤ 104`
  (the certified standard highway `TwoCellDiagonal.stdHighwaySE`).

## Honest list of what is NOT proved

1. **Exact attainment** — `s85_period_law_open` (`∀ m, 0 < m →
   LayerTablePeriod (s83_sharp_period_bound m) m`) is OPEN. The finite-range
   statement plus the period-104 witness do **not** prove it.
2. **No real word attains** `P = 4*m+12` (even `m`) or `P = 4*m+14` (odd `m`);
   this is S83's open span-6 residual attainment question.
3. **No period-exactly-6 table** — `s85_period_six_no_words` proves period 6 is
   *empty* (for any drift); the "period ≥ 6" witness is a period-104 word, not
   a period-6 word.
4. **No claim** that the sharp bound is attained/tight as a minimum — only the
   lower bound `s83_sharp_period_bound m ≤ P` (from S83) is used.

## Notes

- Dependency `S83LayerTablePeriodSharpLowerBound.olean` was missing in this
  checkout and was rebuilt first with the same flags
  (`lean -M1536 -DwarningAsError=true -o S83LayerTablePeriodSharpLowerBound.olean ...`,
  EXIT=0); its `.lean` was not modified.
- No `sorry`/`axiom`/`opaque`/`native_decide`/`implemented_by`/`unsafe`/
  `Lean.ofReduceBool` anywhere in the deliverable; `decide`/`decide +kernel`
  appear only on closed `Bool`/numeral data.
