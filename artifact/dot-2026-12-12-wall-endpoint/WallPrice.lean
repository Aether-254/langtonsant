import WallGeometry
import MirrorReduction

/-!
The remaining open classification at normalized width fourteen is now
the diagonal one only. This file does not assume or assert that the
diagonal fourteen case has already been settled.
-/
namespace LangtonsAnt.Oblique.Wall
open Tilt DiagonalStrip Subband.ProjectedControl

def Price (a b W : Nat) : Prop :=
  14 * max a b ≤ W + (if a < b then 11 else 10) * delta a b + gap a b

structure Gates : Prop where
  pale : White
  dark : Black

variable {s : State} {a b W T H : Nat} {B : Int}

theorem Gates.east (g : Gates) (h : Tube s 0 a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (he : EscapesEast s) :
    Price a b W := by
  let d := max a b
  let c := delta a b
  have hd : 0 < (d:Int) := by unfold d; omega
  have hc : 0 < (c:Int) := by unfold c delta; omega
  by_cases hl : a < b
  · have ht : Band s false d c B W := by
      intro n
      have hh := h n (Nat.zero_le _)
      have hz : (d:Int)*level false (run s n).pos - (c:Int)*advance false (run s n).pos =
          linear a b (run s n).pos := by
        have hc' : (c:Int) = (b:Int)-a := by unfold c delta; omega
        have hd' : d = b := by unfold d; omega
        simp only [hd',hc',level,advance,weight,linear,Bool.false_eq_true,↓reduceIte,
          Int.mul_add,Int.sub_mul]
        omega
      rwa [hz]
    have hv := g.pale.width hd hc hf he ht (Test.not_standard_of_unequal h ha hb hn)
    rw [show 2*(d:Int) = ((2*d : Nat):Int) by omega,Int.gcd_natCast_natCast] at hv
    rw [Price,ite_eq_left hl]
    change 14*d ≤ W+11*c+Nat.gcd (2*d) c
    omega
  · have ht : Band s true d c (-B-W) W := by
      intro n
      have hh := h n (Nat.zero_le _)
      have hz : (d:Int)*level true (run s n).pos - (c:Int)*advance true (run s n).pos =
          -linear a b (run s n).pos := by
        have hc' : (c:Int) = (a:Int)-b := by unfold c delta; omega
        have hd' : d = a := by unfold d; omega
        simp only [hd',hc',level,advance,weight,linear,↓reduceIte,
          Int.mul_neg,Int.mul_add,Int.sub_mul]
        omega
      rw [hz]
      omega
    have hv := g.dark.width hd hc hf (south_of_east h ha he) ht
    rw [show 2*(d:Int) = ((2*d : Nat):Int) by omega,Int.gcd_natCast_natCast] at hv
    rw [Price,ite_eq_right hl]
    change 14*d ≤ W+10*c+Nat.gcd (2*d) c
    omega

theorem Gates.price (g : Gates) (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) : Price a b W := by
  have ht : Tube (run s T) 0 a b B W := by
    intro i _
    rw [← run_add]
    exact h _ (by omega)
  have hs := finiteSupport_run _ hf T
  rcases (h.normalized ha hb).escapes with he | hw
  · exact g.east ht ha hb hn hs he
  · apply g.east (half_tube ht) ha hb hn (finiteSupport_rotate hs .south)
    intro x
    obtain ⟨N,hN⟩ := hw (-x)
    refine ⟨N,fun i hi => ?_⟩
    rw [rotate_run]
    change x < -(run (run s T) i).pos.1
    have := hN i hi
    omega

theorem Price.linear (h : Price a b W) (hn : a ≠ b) :
    14 * min a b + 2 * delta a b ≤ W ∧ (b < a → 14*b + 3*(a-b) ≤ W) := by
  have hg := gap_le hn
  unfold Price at h
  split at h <;> unfold delta at h hg ⊢ <;> omega

theorem Gates.collapse (g : Gates) (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : W ≤ 14*min a b) :
    a = b ∧ ∀ j, T ≤ j → B/a ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B/a+14 := by
  by_cases hn : a=b
  · subst b
    exact ⟨rfl,h.diagonal (H := 14) ha (by omega)⟩
  · have hh := ((g.price h ha hb hn hf).linear hn).1
    unfold delta at hh
    omega

theorem Gates.oriented (g : Gates) (hf : FiniteSupport s.board) :
    OrientedTube 14 s ↔ OrientedSpan 14 s := by
  refine ⟨?_,oriented_of_span⟩
  rintro ⟨r,a,b,T,B,ha,hb,h⟩
  exact ⟨r,B/a,T,(g.collapse h ha hb (finiteSupport_rotate hf r) (Nat.le_refl _)).2⟩

theorem Gates.empty (g : Gates) (hh : H ≤ 14) : Test.anyUnequal H = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨s,hf,a,b,T,B,ha,hb,hn,ht⟩ := (Test.anyUnequal_iff _).mp he
  exact hn (g.collapse ht ha hb hf (Nat.mul_le_mul_right _ hh)).1

theorem Gates.reduction (g : Gates) :
    HighwayConjecture ↔ Test.chordCapture ∧ (∀ H, 14 < H → Test.anyUnequal H = false) ∧
      (∀ W, 13 < W → Test.diagonalCheck W = true) := by
  rw [Test.highway_iff_separated]
  constructor
  · rintro ⟨hc,hu,hd⟩
    exact ⟨hc,fun H _ => hu H,fun W _ => hd W⟩
  · rintro ⟨hc,hu,hd⟩
    refine ⟨hc,fun H => ?_,fun W => ?_⟩
    · by_cases h : H ≤ 14
      · exact g.empty h
      · exact hu _ (by omega)
    · by_cases h : W ≤ 13
      · apply (Test.tube_classify_iff (by decide : 0 < 1) (by decide : 0 < 1) W).mpr
        rintro s hf ⟨T,B,ht⟩
        have hh := ht.diagonal (H := 13) (by decide) (by omega)
        exact Twelve.Certified.span_thirteen_standard hf _ _ hh
      · exact hd _ (by omega)

#print axioms Gates.price
#print axioms Gates.collapse
#print axioms Gates.reduction
end LangtonsAnt.Oblique.Wall
