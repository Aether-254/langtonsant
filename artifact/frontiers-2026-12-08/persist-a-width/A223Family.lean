/-
  A223Family: infinite pure-kernel family of spin-compatible matched blocks.

  Imports A222Survivors (hence A221SpinSym and A219Parity; Std only, no Mathlib).

  GOALS (all pure Lean 4 kernel: 0 `sorry`, 0 `axiom`, 0 `native_decide`,
  no `Classical.choice`; the only axioms used anywhere are `propext` and
  `Quot.sound`, exactly as in the A219/A221/A222 audit):

    1. COMPOSITION LAWS.  Spin-compatibility is the two-parity-state reading
       `MatchAt ∧ MatchAt (spin _)`; equivalently `MatchAt ∧ MatchAtShift`.

         * `both_states_spin_compatible` / `both_states_defect`: a block
           matched at sigma = 0 and at sigma = 1 is spin-compatible and its
           flow defect cancels to (0,0)  (parity dichotomy, the *defect
           cancellation* law).
         * `defectE_cancel` / `defectO_cancel`: defects are additive under
           concatenation, so opposite defects annihilate.
         * `spin_compatible_app_zero`: concatenating two spin-compatible blocks
           is spin-compatible with defect (0,0).

    2. REPEATED CONCATENATION.  `rep n B` is the n-fold concatenation of `B`
       (`rep 0 B` is the empty block).  By induction on `n`, a spin-compatible
       `B` of width `M` yields `rep n B` spin-compatible of width `n * M` with
       defect (0,0).

    3. THE INFINITE FAMILY.  `W0` and `W1` are the two certified width-4
       spin-compatible survivors of A222.  Hence `rep k W0` (and `rep k W1`)
       are spin-compatible, matched at both sigma = 0 and sigma = 1, of width
       `4 * k`, with defect (0,0), for every `k ≥ 0` -- in particular for all
       `k ≥ 1`, an infinite family of arbitrarily large even widths 4k.  The
       known width-1 witnesses `A2`, `B2` are *not* spin-compatible (nonzero
       defect), so width 4 is the smallest spin-compatible unit available.
-/

import A222Survivors

namespace LangtonsAnt.A223

open A219
open A221
open A222

/-! ### 1. Block bundle and repeated concatenation -/

/-- A closed block: four rows `E0 E1 O0 O1` sharing the two parity halves. -/
abbrev Block := Row × Row × Row × Row

/-- Horizontal concatenation of two blocks (componentwise `Row.app`). -/
def appBlock (B C : Block) : Block :=
  (B.1.app C.1, B.2.1.app C.2.1, B.2.2.1.app C.2.2.1, B.2.2.2.app C.2.2.2)

/-- The empty block (width 0).  It is trivially spin-compatible, which makes it
the induction base for `rep`. -/
def empty : Block := (⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩)

/-- n-fold concatenation of a block: `rep 0 B = empty`, `rep (n+1) B = (rep n B).app B`. -/
def rep : Nat → Block → Block
  | 0, _ => empty
  | n + 1, B => appBlock (rep n B) B

/-! ### 2. Defect-cancellation & spin-compatibility composition laws -/

/-- The sigma = 0 and sigma = 1 readings of one block cancel to
spin-compatibility: matched at sigma = 0 and matched at sigma = 1 is exactly
`SpinCompatible`. -/
theorem both_states_spin_compatible {M : Int} {B0 B1 B2 B3 : Row}
    (h : MatchAt M B0 B1 B2 B3) (hs : MatchAtShift M B0 B1 B2 B3) :
    SpinCompatible M B0 B1 B2 B3 := by
  refine ⟨h, ?_⟩
  exact (A221.spin_matchAt_iff_matchAtShift M B0 B1 B2 B3).mpr hs

/-- Defect cancellation: a block admissible in BOTH parity states has zero flow
defect.  (The two parity readings carry opposite defects, which annihilate.) -/
theorem both_states_defect {M : Int} {B0 B1 B2 B3 : Row}
    (h : MatchAt M B0 B1 B2 B3) (hs : MatchAtShift M B0 B1 B2 B3) :
    defectE M B0 B1 = 0 ∧ defectO M B2 B3 = 0 :=
  A219.parity_dichotomy_defect h hs

/-- Additive defect cancellation on the E side: if the E-defects of two matched
blocks sum to zero, their concatenation has E-defect zero. -/
theorem defectE_cancel {M₁ M₂ : Int} {B0 B1 B2 B3 C0 C1 C2 C3 : Row}
    (h : MatchAt M₁ B0 B1 B2 B3) (k : MatchAt M₂ C0 C1 C2 C3)
    (hc : defectE M₁ B0 B1 + defectE M₂ C0 C1 = 0) :
    defectE (M₁ + M₂) (B0.app C0) (B1.app C1) = 0 := by
  rw [A222.defectE_app h k, hc]

/-- Additive defect cancellation on the O side. -/
theorem defectO_cancel {M₁ M₂ : Int} {B0 B1 B2 B3 C0 C1 C2 C3 : Row}
    (h : MatchAt M₁ B0 B1 B2 B3) (k : MatchAt M₂ C0 C1 C2 C3)
    (hc : defectO M₁ B2 B3 + defectO M₂ C2 C3 = 0) :
    defectO (M₁ + M₂) (B2.app C2) (B3.app C3) = 0 := by
  rw [A222.defectO_app h k, hc]

/-- Spin-compatibility and zero defect are preserved by concatenation: the
exact composition law for the spin-compatible matched-block system. -/
theorem spin_compatible_app_zero {M₁ M₂ : Int} {B C : Block}
    (h : SpinCompatible M₁ B.1 B.2.1 B.2.2.1 B.2.2.2)
    (k : SpinCompatible M₂ C.1 C.2.1 C.2.2.1 C.2.2.2) :
    SpinCompatible (M₁ + M₂) (appBlock B C).1 (appBlock B C).2.1
        (appBlock B C).2.2.1 (appBlock B C).2.2.2 ∧
    defectE (M₁ + M₂) (appBlock B C).1 (appBlock B C).2.1 = 0 ∧
    defectO (M₁ + M₂) (appBlock B C).2.2.1 (appBlock B C).2.2.2 = 0 := by
  have hc : SpinCompatible (M₁ + M₂) (appBlock B C).1 (appBlock B C).2.1
      (appBlock B C).2.2.1 (appBlock B C).2.2.2 :=
    A222.spin_compatible_app h k
  have hd := A222.spin_compatible_defect hc
  exact ⟨hc, hd.1, hd.2⟩

/-! ### 3. Repeated concatenation of spin-compatible blocks -/

/-- `(n+1) * M = n * M + M` for the integer width.  (Pure `Int` distributivity;
no induction is needed because `Int.ofNat (n+1)` is already `n + 1`.) -/
theorem nat_succ_mul (n : Nat) (M : Int) :
    ((Nat.succ n : Nat) : Int) * M = (n : Int) * M + M := by
  change ((n : Int) + 1) * M = (n : Int) * M + M
  rw [Int.add_mul, Int.one_mul]

/-- n-fold concatenation preserves matching at sigma = 0. -/
theorem rep_matched {M : Int} {B : Block}
    (h : MatchAt M B.1 B.2.1 B.2.2.1 B.2.2.2) (n : Nat) :
    MatchAt ((n : Int) * M) (rep n B).1 (rep n B).2.1 (rep n B).2.2.1 (rep n B).2.2.2 := by
  induction n with
  | zero =>
      simp
      change MatchAt 0 empty.1 empty.2.1 empty.2.2.1 empty.2.2.2
      decide
  | succ n ih =>
      rw [nat_succ_mul n M]
      exact A222.matched_app ih h

/-- n-fold concatenation preserves spin-compatibility. -/
theorem rep_spin_compatible {M : Int} {B : Block}
    (h : SpinCompatible M B.1 B.2.1 B.2.2.1 B.2.2.2) (n : Nat) :
    SpinCompatible ((n : Int) * M) (rep n B).1 (rep n B).2.1 (rep n B).2.2.1 (rep n B).2.2.2 := by
  induction n with
  | zero =>
      simp
      change SpinCompatible 0 empty.1 empty.2.1 empty.2.2.1 empty.2.2.2
      exact ⟨by decide, by decide⟩
  | succ n ih =>
      rw [nat_succ_mul n M]
      exact A222.spin_compatible_app ih h

/-- n-fold concatenation preserves the sigma = 1 reading (`MatchAt (spin _)`). -/
theorem rep_spin_matched {M : Int} {B : Block}
    (h : SpinCompatible M B.1 B.2.1 B.2.2.1 B.2.2.2) (n : Nat) :
    MatchAt ((n : Int) * M) (spin (rep n B).1) (spin (rep n B).2.1)
      (spin (rep n B).2.2.1) (spin (rep n B).2.2.2) :=
  (rep_spin_compatible h n).2

/-- n-fold concatenation of a spin-compatible block has zero flow defect. -/
theorem rep_defect {M : Int} {B : Block}
    (h : SpinCompatible M B.1 B.2.1 B.2.2.1 B.2.2.2) (n : Nat) :
    defectE ((n : Int) * M) (rep n B).1 (rep n B).2.1 = 0 ∧
    defectO ((n : Int) * M) (rep n B).2.2.1 (rep n B).2.2.2 = 0 :=
  A222.spin_compatible_defect (rep_spin_compatible h n)

/-- n-fold concatenation of a spin-compatible block has width `n * M` on every row. -/
theorem rep_width {M : Int} {B : Block}
    (h : SpinCompatible M B.1 B.2.1 B.2.2.1 B.2.2.2) (n : Nat) :
    Width ((n : Int) * M) (rep n B).1 ∧
    Width ((n : Int) * M) (rep n B).2.1 ∧
    Width ((n : Int) * M) (rep n B).2.2.1 ∧
    Width ((n : Int) * M) (rep n B).2.2.2 := by
  have hm := rep_matched h.1 n
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩

/-! ### 4. The infinite family of spin-compatible blocks of width 4k -/

/-- The k-fold repetition of the slope-0 survivor `W0` (width `4 * k`). -/
def W0rep (k : Nat) : Block := rep k A222.W0

/-- The k-fold repetition of the slope-1 survivor `W1` (width `4 * k`). -/
def W1rep (k : Nat) : Block := rep k A222.W1

/-- `W0rep k` is matched at sigma = 0, width `4 * k`, for every `k`. -/
theorem W0rep_matched (k : Nat) :
    MatchAt (4 * (k : Int)) (W0rep k).1 (W0rep k).2.1 (W0rep k).2.2.1 (W0rep k).2.2.2 := by
  unfold W0rep
  have h := rep_matched A222.W0_matched k
  rw [show ((k : Int) * 4) = 4 * (k : Int) by omega] at h
  exact h

/-- `W0rep k` is matched at sigma = 1 (equivalently its spin is matched at
sigma = 0), width `4 * k`, for every `k`. -/
theorem W0rep_spin_matched (k : Nat) :
    MatchAt (4 * (k : Int)) (spin (W0rep k).1) (spin (W0rep k).2.1)
      (spin (W0rep k).2.2.1) (spin (W0rep k).2.2.2) := by
  unfold W0rep
  have h := rep_spin_compatible A222.W0_spin_compatible k
  rw [show ((k : Int) * 4) = 4 * (k : Int) by omega] at h
  exact h.2

/-- `W0rep k` is spin-compatible of width `4 * k`, for every `k`. -/
theorem W0rep_spin_compatible (k : Nat) :
    SpinCompatible (4 * (k : Int)) (W0rep k).1 (W0rep k).2.1 (W0rep k).2.2.1 (W0rep k).2.2.2 := by
  unfold W0rep
  have h := rep_spin_compatible A222.W0_spin_compatible k
  rw [show ((k : Int) * 4) = 4 * (k : Int) by omega] at h
  exact h

/-- `W0rep k` has width `4 * k` on every row, for every `k`. -/
theorem W0rep_width (k : Nat) :
    Width (4 * (k : Int)) (W0rep k).1 ∧
    Width (4 * (k : Int)) (W0rep k).2.1 ∧
    Width (4 * (k : Int)) (W0rep k).2.2.1 ∧
    Width (4 * (k : Int)) (W0rep k).2.2.2 := by
  have h := W0rep_matched k
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- `W0rep k` has flow defect (0,0), for every `k`. -/
theorem W0rep_defect (k : Nat) :
    defectE (4 * (k : Int)) (W0rep k).1 (W0rep k).2.1 = 0 ∧
    defectO (4 * (k : Int)) (W0rep k).2.2.1 (W0rep k).2.2.2 = 0 :=
  A222.spin_compatible_defect (W0rep_spin_compatible k)

/-- `W1rep k` is matched at sigma = 0, width `4 * k`, for every `k`. -/
theorem W1rep_matched (k : Nat) :
    MatchAt (4 * (k : Int)) (W1rep k).1 (W1rep k).2.1 (W1rep k).2.2.1 (W1rep k).2.2.2 := by
  unfold W1rep
  have h := rep_matched A222.W1_matched k
  rw [show ((k : Int) * 4) = 4 * (k : Int) by omega] at h
  exact h

/-- `W1rep k` is matched at sigma = 1, width `4 * k`, for every `k`. -/
theorem W1rep_spin_matched (k : Nat) :
    MatchAt (4 * (k : Int)) (spin (W1rep k).1) (spin (W1rep k).2.1)
      (spin (W1rep k).2.2.1) (spin (W1rep k).2.2.2) := by
  unfold W1rep
  have h := rep_spin_compatible A222.W1_spin_compatible k
  rw [show ((k : Int) * 4) = 4 * (k : Int) by omega] at h
  exact h.2

/-- `W1rep k` is spin-compatible of width `4 * k`, for every `k`. -/
theorem W1rep_spin_compatible (k : Nat) :
    SpinCompatible (4 * (k : Int)) (W1rep k).1 (W1rep k).2.1 (W1rep k).2.2.1 (W1rep k).2.2.2 := by
  unfold W1rep
  have h := rep_spin_compatible A222.W1_spin_compatible k
  rw [show ((k : Int) * 4) = 4 * (k : Int) by omega] at h
  exact h

/-- `W1rep k` has width `4 * k` on every row, for every `k`. -/
theorem W1rep_width (k : Nat) :
    Width (4 * (k : Int)) (W1rep k).1 ∧
    Width (4 * (k : Int)) (W1rep k).2.1 ∧
    Width (4 * (k : Int)) (W1rep k).2.2.1 ∧
    Width (4 * (k : Int)) (W1rep k).2.2.2 := by
  have h := W1rep_matched k
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- `W1rep k` has flow defect (0,0), for every `k`. -/
theorem W1rep_defect (k : Nat) :
    defectE (4 * (k : Int)) (W1rep k).1 (W1rep k).2.1 = 0 ∧
    defectO (4 * (k : Int)) (W1rep k).2.2.1 (W1rep k).2.2.2 = 0 :=
  A222.spin_compatible_defect (W1rep_spin_compatible k)

/-- The widths `4k` are strictly increasing, so the family is genuinely infinite. -/
theorem W0rep_width_strict_mono (k : Nat) :
    4 * (k : Int) < 4 * ((k + 1 : Nat) : Int) := by omega

/-- For every natural `k` there exists a spin-compatible matched block of width
`4 * k` with defect (0,0). -/
theorem exists_spin_compatible_width (k : Nat) :
    ∃ B : Block,
      SpinCompatible (4 * (k : Int)) B.1 B.2.1 B.2.2.1 B.2.2.2 ∧
      defectE (4 * (k : Int)) B.1 B.2.1 = 0 ∧
      defectO (4 * (k : Int)) B.2.2.1 B.2.2.2 = 0 := by
  refine ⟨W0rep k, W0rep_spin_compatible k, (W0rep_defect k).1, (W0rep_defect k).2⟩

/-! ### 5. Width-1 units are not spin-compatible -/

/-- The known width-1 witness `A2` is not spin-compatible: its E-defect is -2,
whereas every spin-compatible block has defect (0,0).  Hence no width-1 unit is
available and width 4 (`W0`, `W1`) is the smallest spin-compatible seed. -/
theorem A2_not_spin_compatible :
    ¬ SpinCompatible 1 A219.A2.1 A219.A2.2.1 A219.A2.2.2.1 A219.A2.2.2.2 := by
  intro h
  rcases A222.spin_compatible_defect h with ⟨hE, _⟩
  rcases A219.A2_defect with ⟨dE, _⟩
  omega

/-- The known width-1 witness `B2` is not spin-compatible: its O-defect is -2. -/
theorem B2_not_spin_compatible :
    ¬ SpinCompatible 1 A219.B2.1 A219.B2.2.1 A219.B2.2.2.1 A219.B2.2.2.2 := by
  intro h
  rcases A222.spin_compatible_defect h with ⟨_, hO⟩
  rcases A219.B2_defect with ⟨_, dO⟩
  omega

end LangtonsAnt.A223

/-! ### Axiom audit -/

#print axioms LangtonsAnt.A223.both_states_spin_compatible
#print axioms LangtonsAnt.A223.both_states_defect
#print axioms LangtonsAnt.A223.defectE_cancel
#print axioms LangtonsAnt.A223.defectO_cancel
#print axioms LangtonsAnt.A223.spin_compatible_app_zero
#print axioms LangtonsAnt.A223.nat_succ_mul
#print axioms LangtonsAnt.A223.rep_matched
#print axioms LangtonsAnt.A223.rep_spin_compatible
#print axioms LangtonsAnt.A223.rep_spin_matched
#print axioms LangtonsAnt.A223.rep_defect
#print axioms LangtonsAnt.A223.rep_width
#print axioms LangtonsAnt.A223.W0rep_matched
#print axioms LangtonsAnt.A223.W0rep_spin_matched
#print axioms LangtonsAnt.A223.W0rep_spin_compatible
#print axioms LangtonsAnt.A223.W0rep_width
#print axioms LangtonsAnt.A223.W0rep_defect
#print axioms LangtonsAnt.A223.W1rep_matched
#print axioms LangtonsAnt.A223.W1rep_spin_matched
#print axioms LangtonsAnt.A223.W1rep_spin_compatible
#print axioms LangtonsAnt.A223.W1rep_width
#print axioms LangtonsAnt.A223.W1rep_defect
#print axioms LangtonsAnt.A223.W0rep_width_strict_mono
#print axioms LangtonsAnt.A223.exists_spin_compatible_width
#print axioms LangtonsAnt.A223.A2_not_spin_compatible
#print axioms LangtonsAnt.A223.B2_not_spin_compatible
