LANE=P1 FILE=S96PrunerSurvivorCompleteness.lean

# ROUND 28 — Lane P1 report (negative / first-class PASS)

## 1. One-line verdict

The pruner is **NOT window-local below `P`**.  The correct derived window is
exactly `W = P` (= 24 for the target case), so the `2^24` completeness
enumeration cannot be replaced by a `2^W` check for `W ≤ 20` (nor for any
`W ≤ 23`).  This is proved as a theorem with an explicit witness pair, not
assumed.

## 2. Gate numbers

| item | value |
| :--- | :--- |
| deliverable | `scratch-codex/persist-b/S96PrunerSurvivorCompleteness.lean` |
| source lines | 198 |
| wall clock | 1.212 s (single `lean -M1536 -DwarningAsError=true` run) |
| EXIT | 0 |
| error lines in `.log` | 0 |
| `#print axioms` printed / total theorems | 7 / 7 (no `private` helper) |
| md5 (source, before == after final run) | `8314909dab0b83283cfeca76a019c0a1` |
| `sorryAx` in `.log` | none (grep of LOG, not just source) |
| custom `axiom` / `native_decide` / `Lean.ofReduceBool` / `unsafe` / `implemented_by` | none |
| `def … : Prop` counted separately | 2 (`s96_survivorComplete_24`, `s96_no_consistent_word_24`), both explicitly OPEN, never claimed as theorems |

## 3. Per-declaration axiom profile (from the gate `.log`)

```
s96_dir_right_ne_left                : [propext]
s96_prunePrefix_locality             : [propext, Quot.sound]
s96_finalHeading_sensitive_last_bit  : [propext, Quot.sound]
s96_witness_prunePrefix              : [propext]
s96_pruner_not_window_local          : [propext, Quot.sound]
s96_window_is_exactly_P              : [propext, Quot.sound]
s96_no_consistent_word_24_of_complete: [propext, Quot.sound]
```

Axiom set ⊆ {propext, Quot.sound} — the standard set admitted by S87/S93.

## 4. The computed `W`

`W = P`.

Derivation from the actual code (not guessed):

* `candidateGeom P w = decide ((wordTrace w P).2 = .north) && decide (wordDrift P w ≠ (0,0))`.
  `wordTrace w P` recurses one step per bit; its **last** move reads bit `w (P-1)`.
  So the final heading, and hence `candidateGeom`, reads bit `P-1`.
* `phaseOk P w i` reads `w i` (for `i < k ≤ P`) and `priorPhases P w i`, and
  `priorPhases P w i` is built from `wordPos w j` for `j < P` plus the drift
  `wordPos w P`.  By `wordTrace_congr` / `priorPhases_congr` this depends on
  `w` only on `[0, P)`.
* Therefore `prunePrefix P k w` depends on `w` only on `[0, P)` — this is
  `S87.prunePrefix_congr`, re-proved here as `s96_prunePrefix_locality`.

For the target case this gives `W = 24`, **not** `W ≤ 20`.

## 5. The tightness result (step 1 is FALSE — proved, not asserted)

* `s96_dir_right_ne_left d : d.right ≠ d.left` — a right turn and a left turn
  from the same heading never coincide (cases on `d`).
* `s96_finalHeading_sensitive_last_bit (hP : 0 < P) w` — flipping bit `P-1`
  changes `(wordTrace w P).2`.  Proof: `wordTrace_congr` makes the first `P-1`
  steps equal, so the final headings are `turn (w (P-1)) d` vs
  `turn (!(w (P-1))) d`, which differ by `d.right ≠ d.left`.  This is the exact
  obstruction: the final move of the walk reads the last bit.
* `s96_window_is_exactly_P` — locality holds at `W = 24` and fails at `W = 23`,
  so the window is exactly `P`.

## 6. The explicit witness pair (inhabited, `decide +kernel`)

* `s96_witnessA := S87.maskWord 0x2842` — the first mask of
  `S93.survivors24_c0`; a genuine pruner survivor.
* `s96_witnessB := fun i => if i = 23 then !(s96_witnessA i) else s96_witnessA i`
  — the same word with bit 23 flipped.
* `s96_witness_prunePrefix` proves (by `decide +kernel`):
  `prunePrefix 24 12 s96_witnessA = true` and
  `prunePrefix 24 12 s96_witnessB = false`.
* `s96_pruner_not_window_local` proves the `∃` statement:
  `∃ w u, (∀ j < 23, w j = u j) ∧ prunePrefix 24 12 w ≠ prunePrefix 24 12 u`.

The two witnesses agree on `[0, 23)` but differ under the pruner, so **every**
window `W ≤ 23` fails (in particular `W ≤ 20`).

## 7. Precise remaining goal

* `s96_survivorComplete_24 : Prop := S87.survivorComplete 24 12 S93.survivors24`
  — **OPEN**.  This is the exact `2^24 = 16777216`-word enumeration (defeated,
  equal to `S93.s93_complete_24`).
* `s96_no_consistent_word_24 : Prop := ∀ w, ¬ ConsistentWord 24 w` — **OPEN**.
* `s96_no_consistent_word_24_of_complete (h : s96_survivorComplete_24)` —
  **kernel**: completeness + the already-proved survivor scan
  (`S93.s93_s24_survivors_inconsistent`) yields emptiness via `S87.s87_master`.

So the only remaining input is the `2^24` enumeration itself; the window-locality
route to avoid it is now **proved impossible**.

## 8. What is NOT claimed

* `s96_survivorComplete_24` is not proved, not assumed as `axiom`, not weakened.
* `s96_no_consistent_word_24` is not proved unconditionally.
* No claim that `¬ ConsistentWord 24 w` has been established by this file.
* No claim that a smaller `W` exists; the failure is for every `W ≤ 23`.
* `s96_witnessA`/`s96_witnessB` are witness *data* (`Nat → Bool`), not
  propositions; the two `def … : Prop` entries are the open obligations above.
