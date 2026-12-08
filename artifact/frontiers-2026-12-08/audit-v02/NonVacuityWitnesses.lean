/-
  NonVacuityWitnesses.lean -- Zenodo v0.2 audit gate (track D/audit).

  Pure Lean 4 kernel development: no `sorry`, no `axiom`, no `native_decide`,
  no `@[implemented_by`, no `@[extern`, no `unsafe`.

  Each headline theorem in this repository is an implication (or a universally
  quantified statement).  A proof audit must therefore also show that the
  hypotheses of those implications are *inhabited* -- otherwise the headline
  could hold vacuously because its premise is `False`.  This file proves, at
  kernel level, explicit witnesses that populate the four key hypotheses:

    * Core rule fidelity   : the 23-cell `highwaySeed` (from time 0) and the
                             blank board (from time 12080) both reproduce the
                             104-step, drift `(-2,-2)` standard highway.  The
                             folklore "step 9977" transient is superseded by the
                             repository's kernel certificate, whose certified
                             blank-board entry time is `12080`.
    * Front B              : `ConsistentWord 104 certifiedColor` is inhabited,
                             and `wordDrift 104 certifiedColor = (-2,-2)`.
    * Front C              : an explicit finite state and horizon with
                             `rUsedUpTo s N ≤ 2` (in fact rank exactly 2), so
                             `Round70NoStart.mult_le_three_of_rank_le_two_nostart`
                             is non-vacuous.
    * Front A              : the zero-`sorry` witnesses `W0` / `W1` are
                             `SpinCompatible 4`.

  The file imports the headline modules through their compiled `.olean` files
  (multi-directory `LEAN_PATH`), which is the only reason any of the audited
  facts are available without re-deriving the whole dependency chain.
-/
import StandardHighway
import BlankHighway
import PeriodicWord
import DriftRank
import A222Survivors
import Round70NoStart

namespace LangtonsAnt.NonVacuityWitnesses

open LangtonsAnt

/-! ## 1. Core rule fidelity: the standard 104-step `(-2,-2)` highway -/

/-- The explicit 23-cell seed reproduces the 104-step `(-2,-2)` highway from
time 0.  This is the exact kernel witness `StandardHighway.highwaySeed_highway`,
re-exported under the audit namespace. -/
theorem seed_highway_witness : HighwayFrom highwaySeed.toState 0 104 (-2, -2) :=
  highwaySeed_highway

/-- The full kernel certificate behind `seed_highway_witness` (a finite restart
plus a half-plane guard, checked by `decide +kernel` in `StandardHighway`). -/
theorem seed_certificate_witness :
    HighwayCertificate highwaySeed.toState 104 (-2, -2) 0 :=
  highwaySeed_certificate

/-- The blank board reproduces the same 104-step `(-2,-2)` highway from the
kernel-certified entry time `12080` (the repository's certified witness; the
common folklore number `9977` is the transient start, not a kernel lemma). -/
theorem blank_highway_witness : HighwayFrom blank 12080 104 (-2, -2) :=
  blank_highway

/-- The blank board also reproduces the full *standard* highway (periodic turn
word included), not merely the drift. -/
theorem blank_standard_witness : StandardHighwayFrom blank 12080 (-2, -2) :=
  blank_standard

/-! ## 2. Front B: `ConsistentWord 104` is inhabited -/

/-- The 104-step standard highway word (`certifiedColor`) is a consistent word:
its trace returns to heading north and its drift is nonzero. -/
theorem frontB_consistent_inhabited : ConsistentWord 104 certifiedColor :=
  standard_word_consistent

/-- The standard word has exactly the southwest drift `(-2, -2)`. -/
theorem frontB_drift : wordDrift 104 certifiedColor = (-2, -2) :=
  Drift.standard_word_drift

/-- Combined Front-B non-vacuity witness: the standard word is consistent and
carries the `(-2,-2)` drift, so hypotheses of the form
`ConsistentWord 104 w ∧ wordDrift 104 w = (-2,-2)` are genuinely inhabited. -/
theorem frontB_nonvacuous :
    ConsistentWord 104 certifiedColor ∧ wordDrift 104 certifiedColor = (-2, -2) :=
  ⟨standard_word_consistent, Drift.standard_word_drift⟩

/-! ## 3. Front C: `rUsedUpTo s N ≤ 2` is inhabited -/

/- An explicit finite initial state (`blank`) and horizon (`N = 12`) where the
finite-window cycle rank is exactly `2` -- i.e. the hypothesis
`rUsedUpTo s N ≤ 2` of `Round70NoStart.mult_le_three_of_rank_le_two_nostart` is
genuinely satisfiable (and saturated), not an empty assumption. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frontC_rank_blank12 : Round69.rUsedUpTo blank 12 = 2 := by
  rw [Round69.rUsedUpTo_eq_qUsed]
  decide +kernel

/-- The corresponding `≤ 2` form, used directly as the rank hypothesis. -/
theorem frontC_rank_le_two_witness : Round69.rUsedUpTo blank 12 ≤ 2 := by
  rw [frontC_rank_blank12]
  exact Nat.le_refl 2

/-! ## 4. Front A: `SpinCompatible 4` is inhabited -/

/-- The `W0` survivor block is `SpinCompatible 4` (matched in both starting
parity states), proved without `sorry`/`axiom`/`native_decide`. -/
theorem frontA_W0_spin_compatible :
    A222.SpinCompatible 4 A222.W0.1 A222.W0.2.1 A222.W0.2.2.1 A222.W0.2.2.2 :=
  A222.W0_spin_compatible

/-- The `W1` survivor block is likewise `SpinCompatible 4`. -/
theorem frontA_W1_spin_compatible :
    A222.SpinCompatible 4 A222.W1.1 A222.W1.2.1 A222.W1.2.2.1 A222.W1.2.2.2 :=
  A222.W1_spin_compatible

end LangtonsAnt.NonVacuityWitnesses
