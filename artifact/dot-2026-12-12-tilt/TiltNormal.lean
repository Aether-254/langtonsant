import TiltPlacement

/-!
# Lower width bounds in the original coordinates

Neither a drift, a period, nor a speed is input. Bounded comparable
diameter gives escape to one end; rotation by a half turn, when needed,
preserves the normal up to reversing the strip's levels.
-/
namespace LangtonsAnt.Oblique
open DiagonalStrip

variable {s : State} {T a b W : Nat} {B : Int}

namespace Tilt

def delta (a b : Nat) := max a b - min a b

def Lower (a b W : Nat) : Prop :=
  12 * max a b ≤ W + 10 * delta a b + Nat.gcd (2 * max a b) (delta a b)

theorem south_of_east (h : Tube s 0 a b B W) (ha : 0 < a) (he : EscapesEast s) :
    Unbounded s true := by
  intro u
  obtain ⟨N,hN⟩ := he (max 0 (B + W + (b:Int)*u))
  have hl := hN N (Nat.le_refl _)
  refine ⟨N,?_⟩
  change u ≤ -(run s N).pos.2
  by_cases hy : -u ≤ (run s N).pos.2
  · have hx := Int.mul_le_mul_of_nonneg_right (show 1 ≤ (a:Int) by omega)
      (show 0 ≤ (run s N).pos.1 by omega)
    have hv := Int.mul_le_mul_of_nonneg_left hy (Int.natCast_nonneg b)
    rw [Int.one_mul] at hx
    rw [Int.mul_neg] at hv
    have hh := (h N (Nat.zero_le _)).2
    unfold linear at hh
    omega
  · omega

theorem lower_east (h : Tube s 0 a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (he : EscapesEast s) : Lower a b W := by
  let d := max a b
  let c := delta a b
  have hd : 0 < (d:Int) := by unfold d; omega
  have hc := Int.natCast_nonneg c
  have ht : 12 * (d:Int) ≤ (W:Int) + 10 * (c:Int) + (Int.gcd (2*d) c : Int) := by
    by_cases hle : a ≤ b
    · have hu : Unbounded s false := by
        intro u
        obtain ⟨N,hN⟩ := he u
        exact ⟨N,Int.le_of_lt (hN N (Nat.le_refl _))⟩
      apply width (L := B) hd hc hf hu
      intro n
      have hs := h n (Nat.zero_le _)
      have hz : (d:Int)*level false (run s n).pos - (c:Int)*advance false (run s n).pos =
          linear a b (run s n).pos := by
        have hl : (c:Int) = (b:Int)-a := by unfold c delta; omega
        have hx : d=b := by unfold d; omega
        simp only [hx,hl,level,advance,weight,linear,Bool.false_eq_true,↓reduceIte,
          Int.mul_add,Int.sub_mul]
        omega
      rwa [hz]
    · apply width (L := -B-W) hd hc hf (south_of_east h ha he)
      intro n
      have hs := h n (Nat.zero_le _)
      have hz : (d:Int)*level true (run s n).pos - (c:Int)*advance true (run s n).pos =
          -linear a b (run s n).pos := by
        have hl : (c:Int) = (a:Int)-b := by unfold c delta; omega
        have hx : d=a := by unfold d; omega
        simp only [hx,hl,level,advance,weight,linear,↓reduceIte,
          Int.mul_neg,Int.mul_add,Int.sub_mul]
        omega
      rw [hz]
      omega
  rw [show 2*(d:Int) = ((2*d : Nat):Int) by omega,Int.gcd_natCast_natCast] at ht
  change 12*d ≤ W + 10*c + Nat.gcd (2*d) c
  omega

theorem half_tube (h : Tube s 0 a b B W) :
    Tube (rotateState .south s) 0 a b (-B-W) W := by
  intro n hn
  have hs := h n hn
  rw [rotate_run]
  simp only [linear,rotateState,rotatePoint,Int.mul_neg] at hs ⊢
  omega

end Tilt

theorem Tube.lower (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) : Tilt.Lower a b W := by
  have ht : Tube (run s T) 0 a b B W := by
    intro i _
    rw [← run_add]
    exact h _ (by omega)
  have hs := finiteSupport_run _ hf T
  rcases (h.normalized ha hb).escapes with he | hw
  · exact Tilt.lower_east ht ha hb hs he
  · apply Tilt.lower_east (Tilt.half_tube ht) ha hb (finiteSupport_rotate hs .south)
    intro x
    obtain ⟨N,hN⟩ := hw (-x)
    refine ⟨N,fun i hi => ?_⟩
    rw [rotate_run]
    change x < -(run (run s T) i).pos.1
    have := hN i hi
    omega

theorem Tube.unequal_width (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) : max a b + 11 * min a b ≤ W := by
  have hh := h.lower ha hb hf
  have hg := Nat.le_of_dvd (by unfold Tilt.delta; omega : 0 < Tilt.delta a b)
    (Nat.gcd_dvd_right (2 * max a b) (Tilt.delta a b))
  unfold Tilt.Lower Tilt.delta at hh
  unfold Tilt.delta at hg
  omega

end LangtonsAnt.Oblique
