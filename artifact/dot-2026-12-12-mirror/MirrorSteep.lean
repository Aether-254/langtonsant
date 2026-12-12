import MirrorGeometry

namespace LangtonsAnt.Oblique.Mirror
open Tilt DiagonalStrip

variable {s : State} {D : WidthTen.Row → Prop} {a b W T : Nat} {B : Int}

def SteepCost (a b W : Nat) := 14*a ≤ W + 13*(a-b) + Nat.gcd (2*a) (a-b)

theorem steep_east (tab : Table D) (h : Tube s 0 a b B W) (hba : b < a)
    (hf : FiniteSupport s.board) (he : EscapesEast s) : SteepCost a b W := by
  let c := a-b
  have hd : 0 < (a:Int) := by omega
  have hc : 0 < (c:Int) := by unfold c; omega
  have ht : 14 * (a:Int) ≤ (W:Int) + 13 * (c:Int) + (Int.gcd (2*a) c : Int) := by
    apply width (L := -B-W) tab hd hc hf (south_of_east h (by omega) he)
    intro n
    have hs := h n (Nat.zero_le _)
    have hz : (a:Int)*level true (run s n).pos - (c:Int)*advance true (run s n).pos =
        -linear a b (run s n).pos := by
      have hl : (c:Int) = (a:Int)-b := by unfold c; omega
      simp only [hl,level,advance,weight,linear,↓reduceIte,
        Int.mul_neg,Int.mul_add,Int.sub_mul]
      omega
    rw [hz]
    omega
  rw [show 2*(a:Int) = ((2*a : Nat):Int) by omega,Int.gcd_natCast_natCast] at ht
  change 14*a ≤ W + 13*c + Nat.gcd (2*a) c
  omega

theorem steep (tab : Table D) (h : Tube s T a b B W) (hb : 0 < b)
    (hba : b < a) (hf : FiniteSupport s.board) : SteepCost a b W := by
  have ht : Tube (run s T) 0 a b B W := by
    intro i _
    rw [← run_add]
    exact h _ (by omega)
  have hs := finiteSupport_run _ hf T
  rcases (h.normalized (by omega) hb).escapes with he | hw
  · exact steep_east tab ht hba hs he
  · apply steep_east tab (half_tube ht) hba (finiteSupport_rotate hs .south)
    intro x
    obtain ⟨N,hN⟩ := hw (-x)
    refine ⟨N,fun i hi => ?_⟩
    rw [rotate_run]
    change x < -(run (run s T) i).pos.1
    have := hN i hi
    omega

theorem SteepCost.lower (hc : SteepCost a b W) (hba : b < a) : 14*b ≤ W := by
  have := Nat.gcd_le_right (2*a) (show 0 < a-b by omega)
  unfold SteepCost at hc
  omega

/-- Equality requires the phase-locking gcd to equal the tilt itself. -/
theorem SteepCost.boundary (hc : SteepCost a b W) (hba : b < a) (hw : W ≤ 14*b) :
    W = 14*b ∧ (a-b) ∣ 2*b := by
  have hl := hc.lower hba
  have hg := Nat.gcd_le_right (2*a) (show 0 < a-b by omega)
  unfold SteepCost at hc
  have hd : Nat.gcd (2*a) (a-b) ∣ 2*a := Nat.gcd_dvd_left _ _
  rw [show Nat.gcd (2*a) (a-b) = a-b by omega] at hd
  refine ⟨by omega,?_⟩
  rw [show 2*b = 2*a-2*(a-b) by omega]
  exact Nat.dvd_sub hd (Nat.dvd_mul_left _ _)

#print axioms steep
#print axioms SteepCost.boundary
end LangtonsAnt.Oblique.Mirror
