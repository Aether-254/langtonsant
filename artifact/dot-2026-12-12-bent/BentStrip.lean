import BentPlateau
import FluxDensity

/-!
# A uniform strip bound independent of denominator near either axis
-/

namespace LangtonsAnt.Bent
open Mouth.Pocket.Ten (rangeSize)
open NearAxis (level)
open NearAxis.Flux (major minor)

def Strip (a b L U : Int) (p : Point) : Prop :=
  L≤level a b p ∧ level a b p≤U

variable {a b L U : Int} {s : State} {n : Nat}

theorem strip_stable (ha : 0<a) (hs : 21*(b.natAbs:Int)≤a) (hw : U-L<10*a) :
    Admissible 41 10 (Strip a b L U) := by
  apply admissible_of_stable (edge_stable ha hs U)
  intro p hp
  unfold Strip level at hp
  have h₁ : p.1≤(U-b*p.2)/a := by
    apply (Int.le_ediv_iff_mul_le ha).mpr
    rw [Int.mul_comm]
    omega
  have h₂ : (U-b*p.2)/a<p.1+10 := by
    apply (Int.ediv_lt_iff_lt_mul ha).mpr
    rw [Int.add_mul,Int.mul_comm p.1]
    omega
  unfold edge
  omega

private theorem signed (ha : 0<(a.natAbs:Int)) (hs : 21*(b.natAbs:Int)≤a.natAbs)
    (hw : U-L<10*(a.natAbs:Int)) : Admissible 41 10 (Strip a b L U) := by
  by_cases h : 0<a
  · rw [Int.natAbs_of_nonneg (Int.le_of_lt h)] at hs hw
    exact strip_stable h hs hw
  have he : (a.natAbs:Int)= -a := by omega
  rw [he] at ha hs hw
  have hstrip : Strip a b L U=Strip (-a) (-b) (-U) (-L) := by
    funext p
    apply propext
    simp only [Strip,level,Int.neg_mul]
    omega
  rw [hstrip]
  exact strip_stable ha (by rw [Int.natAbs_neg];exact hs) (by omega)

/-- The normal may be signed, unnormalized, and arbitrarily large.
The admissibility parameters 41 and 10 never depend on it. -/
theorem strip_admissible (ha : 0<major a b) (hs : 21*minor a b≤major a b)
    (hw : U-L<10*major a b) : Admissible 41 10 (Strip a b L U) := by
  unfold major minor at *
  by_cases h : (b.natAbs:Int)≤a.natAbs
  · rw [Int.max_eq_left h] at ha hs hw
    rw [Int.min_eq_right h] at hs
    exact signed ha hs hw
  have h' : (a.natAbs:Int)≤b.natAbs := by omega
  rw [Int.max_eq_right h'] at ha hs hw
  rw [Int.min_eq_left h'] at hs
  have ht : Admissible 41 10 (Strip b (-a) L U) :=
    signed ha (by rw [Int.natAbs_neg];exact hs) hw
  obtain ⟨d,h₁,h₂⟩ := ht
  have he : turnRegion d (Strip b (-a) L U) =
      turnRegion d.right (Strip a b L U) := by
    funext p
    apply propext
    cases d <;> simp [turnRegion,Strip,level,Direction.right,inverseRotation,rotatePoint,
      Int.mul_neg,Int.neg_mul] <;> omega
  rw [he] at h₁ h₂
  exact ⟨_,h₁,h₂⟩

theorem exterior_eq (a b L U : Int) (s : State) (n : Nat) :
    exterior (Strip a b L U) s n=NearAxis.Flux.exterior a b L U s n := by
  classical
  unfold exterior NearAxis.Flux.exterior
  apply List.filter_congr
  intro p _
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    have hh := of_decide_eq_true h
    unfold Strip at hh
    apply decide_eq_true
    omega
  · intro h
    have hh := of_decide_eq_true h
    apply decide_eq_true
    unfold Strip
    omega

theorem ink_eq (a b L U : Int) (s : State) (n : Nat) :
    ink (Strip a b L U) s n=NearAxis.Flux.ink a b L U s n := by
  unfold ink NearAxis.Flux.ink
  apply List.filter_congr
  intro p _
  simp only [Strip,and_assoc]

theorem strip_bound (s : State) (n : Nat)
    (ha : 0<major a b) (hs : 21*minor a b≤major a b) (hw : U-L<10*major a b) :
    rangeSize s n ≤ 411*(NearAxis.Flux.exterior a b L U s n).length+
      410*(NearAxis.Flux.ink a b L U s n).length+830 := by
  have := adaptive_bound s n (strip_admissible ha hs hw)
  rw [exterior_eq,ink_eq] at this
  omega

/-- Uniform over all near-axial normals, sizes and locations after n.
The density is on distinct support, not elapsed time. -/
theorem strip_density (hf : FiniteSupport s.board) {r d : Nat} (hr : 411*r<d) :
    ∃ N, ∀ n≥N, ∀ a b L U : Int,
      0<major a b → 21*minor a b≤major a b → U-L<10*major a b →
      r*rangeSize s n ≤ d*(NearAxis.Flux.exterior a b L U s n).length := by
  obtain ⟨N,hN⟩ := support_density (R:=41) (W:=10) hf hr
  refine ⟨N,?_⟩
  intro n hn a b L U ha hs hw
  rw [←exterior_eq]
  exact hN n hn _ (strip_admissible ha hs hw)

end LangtonsAnt.Bent
