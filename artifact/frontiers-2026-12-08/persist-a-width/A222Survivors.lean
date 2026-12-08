/-
  A222Survivors: kernelized n = 8 exhaustive survivor structure.

  Job #3 (`daytona-jobs/local-n8-exhaustive/n8_joint_survivors.md`) scanned the
  whole matched constant-flow space at n = 8 (3,276,100 blocks) and found
  EXACTLY 8 joint survivors of both parity readings (b) and (c); every one has
  `defect = (0,0)` and cut `[2]` or `[6]` (a 2+6 or 6+2 composition).  This
  module turns that into a pure-kernel certificate.

  STRUCTURE (imports A221SpinSym, hence A219Parity; Std only, no Mathlib):

    * composition preserves `MatchAt`, `Width`, `defectE`, `defectO`
      (`Width_app`, `matched_app`, `defectE_app`, `defectO_app`);
    * composition preserves the sigma = 1 reading `MatchAtShift`
      (`matched_shift_app`);
    * `SpinCompatible M B` := matched at sigma = 0 AND matched at sigma = 1
      (the latter expressed as `MatchAt (spin B)`).  Spin-compatible blocks
      have defect (0,0) (`spin_compatible_defect`), the two-step spin orbit is
      stable (`spin2_matchAt_iff_matchAt`), and spin-compatibility is preserved
      by concatenation (`spin_compatible_app`).

  WITNESSES (machine-certified with `decide`, zero `native_decide`, zero
  `sorry`, zero `axiom`):

    * `W0` (slope 0, cuts [6], a 6+2 composition `S0C6pre ++ B2`):
         10001101 / 00101101 / 01111000 / 01101100
    * `W1` (slope 1, cuts [2], a 2+6 composition `A2 ++ S1C2suf`):
         00011110 / 00011011 / 10110100 / 10011100

  Each is shown to satisfy `MatchAt 4`, `Width 4` on every row,
  `defect = (0,0)`, and `MatchAt 4 (spin _)` (so they survive both parity
  readings), with an explicit 6+2 / 2+6 decomposition into matched sub-blocks.
-/

import A221SpinSym

namespace LangtonsAnt.A222

open A219

/-! ### 1. Composition structure of the closed-block system -/

/-- Concatenation of two matched half-widths preserves `Width`. -/
theorem Width_app {M₁ M₂ : Int} {r s : Row} (hr : Width M₁ r) (hs : Width M₂ s) :
    Width (M₁ + M₂) (r.app s) := A219.Width_app hr hs

/-- Concatenation of matched sub-blocks is matched (sigma = 0 reading). -/
theorem matched_app {M₁ M₂ : Int} {B0 B1 B2 B3 C0 C1 C2 C3 : Row}
    (h : MatchAt M₁ B0 B1 B2 B3) (k : MatchAt M₂ C0 C1 C2 C3) :
    MatchAt (M₁ + M₂) (B0.app C0) (B1.app C1) (B2.app C2) (B3.app C3) :=
  A219.matched_app h k

/-- The E-side flow defect is additive over concatenation. -/
theorem defectE_app {M₁ M₂ : Int} {B0 B1 B2 B3 C0 C1 C2 C3 : Row}
    (h : MatchAt M₁ B0 B1 B2 B3) (k : MatchAt M₂ C0 C1 C2 C3) :
    defectE (M₁ + M₂) (B0.app C0) (B1.app C1) = defectE M₁ B0 B1 + defectE M₂ C0 C1 :=
  A219.defect_app_E h k

/-- The O-side flow defect is additive over concatenation. -/
theorem defectO_app {M₁ M₂ : Int} {B0 B1 B2 B3 C0 C1 C2 C3 : Row}
    (h : MatchAt M₁ B0 B1 B2 B3) (k : MatchAt M₂ C0 C1 C2 C3) :
    defectO (M₁ + M₂) (B2.app C2) (B3.app C3) = defectO M₁ B2 B3 + defectO M₂ C2 C3 :=
  A219.defect_app_O h k

/-- Concatenation of sub-blocks matched in the sigma = 1 reading is matched in
the sigma = 1 reading.  (The shift-side analogue of `matched_app`; this is what
makes `spin` compatible with composition, via `spin_matchAt_iff_matchAtShift`.) -/
theorem matched_shift_app {M₁ M₂ : Int} {B0 B1 B2 B3 C0 C1 C2 C3 : Row}
    (h : MatchAtShift M₁ B0 B1 B2 B3) (k : MatchAtShift M₂ C0 C1 C2 C3) :
    MatchAtShift (M₁ + M₂) (B0.app C0) (B1.app C1) (B2.app C2) (B3.app C3) := by
  obtain ⟨w0, w1, w2, w3, e0, e1, e2, e3⟩ := h
  obtain ⟨v0, v1, v2, v3, f0, f1, f2, f3⟩ := k
  refine ⟨A219.Width_app w0 v0, A219.Width_app w1 v1, A219.Width_app w2 v2, A219.Width_app w3 v3,
    ?_, ?_, ?_, ?_⟩ <;>
    simp only [Row.ones_app, Row.sgn_app] <;> omega

/-! ### 2. Spin orbit and spin-compatibility -/

/-- A block is spin-compatible when it is matched at sigma = 0 and its column
spin is also matched at sigma = 0; equivalently (A221) it is matched in both
starting parity states. -/
def SpinCompatible (M : Int) (B0 B1 B2 B3 : Row) : Prop :=
  MatchAt M B0 B1 B2 B3 ∧ MatchAt M (A221.spin B0) (A221.spin B1) (A221.spin B2) (A221.spin B3)

/-- Spin-compatible blocks carry zero flow defect: `defect = (0,0)`. -/
theorem spin_compatible_defect {M : Int} {B0 B1 B2 B3 : Row}
    (h : SpinCompatible M B0 B1 B2 B3) :
    defectE M B0 B1 = 0 ∧ defectO M B2 B3 = 0 :=
  A221.parity_dichotomy_spin_defect M B0 B1 B2 B3 h.1 h.2

/-- The two-step spin orbit is stable on the sigma = 0 matching relation. -/
theorem spin2_matchAt_iff_matchAt (M : Int) (B0 B1 B2 B3 : Row) :
    MatchAt M (A221.spin (A221.spin B0)) (A221.spin (A221.spin B1))
      (A221.spin (A221.spin B2)) (A221.spin (A221.spin B3)) ↔ MatchAt M B0 B1 B2 B3 := by
  rw [A221.spin_matchAt_iff_matchAtShift M (A221.spin B0) (A221.spin B1)
        (A221.spin B2) (A221.spin B3)]
  exact A221.spin_matchAtShift_iff_matchAt M B0 B1 B2 B3

/-- Concatenation preserves spin-compatibility: matched-in-both-states blocks
compose to a matched-in-both-states block (hence defect (0,0)). -/
theorem spin_compatible_app {M₁ M₂ : Int} {B0 B1 B2 B3 C0 C1 C2 C3 : Row}
    (h : SpinCompatible M₁ B0 B1 B2 B3) (k : SpinCompatible M₂ C0 C1 C2 C3) :
    SpinCompatible (M₁ + M₂) (B0.app C0) (B1.app C1) (B2.app C2) (B3.app C3) := by
  refine ⟨matched_app h.1 k.1, ?_⟩
  have hs : MatchAtShift (M₁ + M₂) (B0.app C0) (B1.app C1) (B2.app C2) (B3.app C3) := by
    exact matched_shift_app
      ((A221.spin_matchAt_iff_matchAtShift M₁ B0 B1 B2 B3).mp h.2)
      ((A221.spin_matchAt_iff_matchAtShift M₂ C0 C1 C2 C3).mp k.2)
  exact (A221.spin_matchAt_iff_matchAtShift (M₁ + M₂) (B0.app C0) (B1.app C1)
        (B2.app C2) (B3.app C3)).mpr hs

/-! ### 3. The two certified n = 8 survivor witnesses -/

/-- Slope-0 6-prefix of `W0` (cut at 6, i.e. a 6+2 composition):
rows `100011 / 001011 / 011110 / 011011`, matched at half-width 3. -/
def S0C6pre : Row × Row × Row × Row :=
  (⟨[true, false, true], [false, false, true]⟩,
   ⟨[false, true, true], [false, false, true]⟩,
   ⟨[false, true, true], [true, true, false]⟩,
   ⟨[false, true, true], [true, false, true]⟩)

/-- Slope-1 6-suffix of `W1` (cut at 2, i.e. a 2+6 composition):
rows `011110 / 011011 / 110100 / 011100`, matched at half-width 3. -/
def S1C2suf : Row × Row × Row × Row :=
  (⟨[false, true, true], [true, true, false]⟩,
   ⟨[false, true, true], [true, false, true]⟩,
   ⟨[true, false, false], [true, true, false]⟩,
   ⟨[false, true, false], [true, true, false]⟩)

/-- Survivor `W0` (slope 0, cuts [6]): `10001101 / 00101101 / 01111000 / 01101100`,
the 6+2 composition `S0C6pre ++ B2`. -/
def W0 : Row × Row × Row × Row :=
  (S0C6pre.1.app A219.B2.1,
   S0C6pre.2.1.app A219.B2.2.1,
   S0C6pre.2.2.1.app A219.B2.2.2.1,
   S0C6pre.2.2.2.app A219.B2.2.2.2)

/-- Survivor `W1` (slope 1, cuts [2]): `00011110 / 00011011 / 10110100 / 10011100`,
the 2+6 composition `A2 ++ S1C2suf`. -/
def W1 : Row × Row × Row × Row :=
  (A219.A2.1.app S1C2suf.1,
   A219.A2.2.1.app S1C2suf.2.1,
   A219.A2.2.2.1.app S1C2suf.2.2.1,
   A219.A2.2.2.2.app S1C2suf.2.2.2)

/-! ### 4. Sub-block certificates (decide, pure kernel) -/

theorem S0C6pre_matched : MatchAt 3 S0C6pre.1 S0C6pre.2.1 S0C6pre.2.2.1 S0C6pre.2.2.2 := by decide

theorem S0C6pre_defect :
    defectE 3 S0C6pre.1 S0C6pre.2.1 = 0 ∧ defectO 3 S0C6pre.2.2.1 S0C6pre.2.2.2 = 2 := by decide

theorem S1C2suf_matched : MatchAt 3 S1C2suf.1 S1C2suf.2.1 S1C2suf.2.2.1 S1C2suf.2.2.2 := by decide

theorem S1C2suf_defect :
    defectE 3 S1C2suf.1 S1C2suf.2.1 = 2 ∧ defectO 3 S1C2suf.2.2.1 S1C2suf.2.2.2 = 0 := by decide

/-! ### 5. Survivor `W0` certificates -/

theorem W0_matched : MatchAt 4 W0.1 W0.2.1 W0.2.2.1 W0.2.2.2 := by
  unfold W0
  exact matched_app S0C6pre_matched A219.B2_matched

theorem W0_rows_width :
    Width 4 W0.1 ∧ Width 4 W0.2.1 ∧ Width 4 W0.2.2.1 ∧ Width 4 W0.2.2.2 := by decide

theorem W0_defect :
    defectE 4 W0.1 W0.2.1 = 0 ∧ defectO 4 W0.2.2.1 W0.2.2.2 = 0 := by
  have e := defectE_app S0C6pre_matched A219.B2_matched
  have o := defectO_app S0C6pre_matched A219.B2_matched
  obtain ⟨p1, p2⟩ := S0C6pre_defect
  obtain ⟨b1, b2⟩ := A219.B2_defect
  have h4 : ((3 : Int) + 1) = 4 := by decide
  rw [h4] at e o
  unfold W0
  exact ⟨by rw [e, p1, b1]; omega, by rw [o, p2, b2]; omega⟩

theorem W0_spin_matched :
    MatchAt 4 (A221.spin W0.1) (A221.spin W0.2.1) (A221.spin W0.2.2.1) (A221.spin W0.2.2.2) := by
  decide

theorem W0_spin_compatible : SpinCompatible 4 W0.1 W0.2.1 W0.2.2.1 W0.2.2.2 :=
  ⟨W0_matched, W0_spin_matched⟩

/-- Explicit 6+2 decomposition of `W0` into the matched 6-block `S0C6pre` and the
matched 2-block `B2`. -/
theorem W0_decomp :
    W0.1 = S0C6pre.1.app A219.B2.1 ∧
    W0.2.1 = S0C6pre.2.1.app A219.B2.2.1 ∧
    W0.2.2.1 = S0C6pre.2.2.1.app A219.B2.2.2.1 ∧
    W0.2.2.2 = S0C6pre.2.2.2.app A219.B2.2.2.2 := ⟨rfl, rfl, rfl, rfl⟩

/-! ### 6. Survivor `W1` certificates -/

theorem W1_matched : MatchAt 4 W1.1 W1.2.1 W1.2.2.1 W1.2.2.2 := by
  unfold W1
  exact matched_app A219.A2_matched S1C2suf_matched

theorem W1_rows_width :
    Width 4 W1.1 ∧ Width 4 W1.2.1 ∧ Width 4 W1.2.2.1 ∧ Width 4 W1.2.2.2 := by decide

theorem W1_defect :
    defectE 4 W1.1 W1.2.1 = 0 ∧ defectO 4 W1.2.2.1 W1.2.2.2 = 0 := by
  have e := defectE_app A219.A2_matched S1C2suf_matched
  have o := defectO_app A219.A2_matched S1C2suf_matched
  obtain ⟨a1, a2⟩ := A219.A2_defect
  obtain ⟨s1, s2⟩ := S1C2suf_defect
  have h4 : ((1 : Int) + 3) = 4 := by decide
  rw [h4] at e o
  unfold W1
  exact ⟨by rw [e, a1, s1]; omega, by rw [o, a2, s2]; omega⟩

theorem W1_spin_matched :
    MatchAt 4 (A221.spin W1.1) (A221.spin W1.2.1) (A221.spin W1.2.2.1) (A221.spin W1.2.2.2) := by
  decide

theorem W1_spin_compatible : SpinCompatible 4 W1.1 W1.2.1 W1.2.2.1 W1.2.2.2 :=
  ⟨W1_matched, W1_spin_matched⟩

/-- Explicit 2+6 decomposition of `W1` into the matched 2-block `A2` and the
matched 6-block `S1C2suf`. -/
theorem W1_decomp :
    W1.1 = A219.A2.1.app S1C2suf.1 ∧
    W1.2.1 = A219.A2.2.1.app S1C2suf.2.1 ∧
    W1.2.2.1 = A219.A2.2.2.1.app S1C2suf.2.2.1 ∧
    W1.2.2.2 = A219.A2.2.2.2.app S1C2suf.2.2.2 := ⟨rfl, rfl, rfl, rfl⟩

end LangtonsAnt.A222

/-! ### Axiom audit -/

#print axioms LangtonsAnt.A222.Width_app
#print axioms LangtonsAnt.A222.matched_app
#print axioms LangtonsAnt.A222.defectE_app
#print axioms LangtonsAnt.A222.defectO_app
#print axioms LangtonsAnt.A222.matched_shift_app
#print axioms LangtonsAnt.A222.spin_compatible_defect
#print axioms LangtonsAnt.A222.spin2_matchAt_iff_matchAt
#print axioms LangtonsAnt.A222.spin_compatible_app
#print axioms LangtonsAnt.A222.S0C6pre_matched
#print axioms LangtonsAnt.A222.S0C6pre_defect
#print axioms LangtonsAnt.A222.S1C2suf_matched
#print axioms LangtonsAnt.A222.S1C2suf_defect
#print axioms LangtonsAnt.A222.W0_matched
#print axioms LangtonsAnt.A222.W0_rows_width
#print axioms LangtonsAnt.A222.W0_defect
#print axioms LangtonsAnt.A222.W0_spin_matched
#print axioms LangtonsAnt.A222.W0_spin_compatible
#print axioms LangtonsAnt.A222.W0_decomp
#print axioms LangtonsAnt.A222.W1_matched
#print axioms LangtonsAnt.A222.W1_rows_width
#print axioms LangtonsAnt.A222.W1_defect
#print axioms LangtonsAnt.A222.W1_spin_matched
#print axioms LangtonsAnt.A222.W1_spin_compatible
#print axioms LangtonsAnt.A222.W1_decomp
