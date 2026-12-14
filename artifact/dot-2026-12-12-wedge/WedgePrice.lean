import WedgePlacement
import ExitPrice

namespace LangtonsAnt.Oblique.Wedge
open Tilt DiagonalStrip

variable {s : State} {a b W T : Nat} {L : Int} {good : Nat → Bool}

def Price (a b W : Nat) : Prop :=
  16*b ≤ W + 10*(a-b) + Nat.gcd (2*b) (a-b)

theorem east_price (htab : Corner.Safe good) (h : Tube s 0 a b L W)
    (hb : 0 < b) (hab : b < a) (hf : FiniteSupport s.board) (he : EscapesEast s) :
    Price a b W := by
  let c := a-b
  have heq (p : Point) : linear a b p = (b:Int)*weight p + c*p.1 := by
    have hc : (c:Int) = (a:Int)-b := by unfold c;omega
    simp only [linear,weight,hc,Int.mul_add,Int.sub_mul]
    omega
  have hs (t : Nat) :
      L ≤ (b:Int)*weight (run s t).pos + c*(run s t).pos.1 ∧
      (b:Int)*weight (run s t).pos + c*(run s t).pos.1 ≤ L+W := by
    rw [←heq]
    exact h t (Nat.zero_le _)
  have hv := east htab (by omega : 0 < (b:Int)) (Int.natCast_nonneg c) hf he
    (Test.not_standard_of_unequal h (by omega) hb (by omega)) hs
  rw [show 2*(b:Int)=((2*b:Nat):Int) by omega,Int.gcd_natCast_natCast] at hv
  change 16*b ≤ W + 10*c + Nat.gcd (2*b) c
  omega

theorem price (htab : Corner.Safe good) (h : Tube s T a b L W)
    (hb : 0 < b) (hab : b < a) (hf : FiniteSupport s.board) : Price a b W := by
  have ht : Tube (run s T) 0 a b L W := by
    intro i _
    rw [←run_add]
    exact h _ (by omega)
  have hs := finiteSupport_run _ hf T
  rcases (h.normalized (by omega) hb).escapes with he | hw
  · exact east_price htab ht hb hab hs he
  · apply east_price htab (half_tube ht) hb hab (finiteSupport_rotate hs .south)
    intro x
    obtain ⟨N,hN⟩ := hw (-x)
    refine ⟨N,fun i hi => ?_⟩
    rw [rotate_run]
    change x < -(run (run s T) i).pos.1
    have := hN i hi
    omega

theorem combined (hab : b < a) (hh : Exit.Price a b W) (hg : Price a b W) :
    218*b ≤ 15*W ∧ (15*W ≤ 218*b → ∃ m : Nat, a=17*m ∧ b=15*m ∧ W=218*m) := by
  have hc := Nat.gcd_le_right (2*a) (by omega : 0 < a-b)
  have hc' := Nat.gcd_le_right (2*b) (by omega : 0 < a-b)
  unfold Price at hg
  unfold Exit.Price at hh
  refine ⟨by omega,fun _ => ⟨8*(a-b)-b,by omega,by omega,by omega⟩⟩

end LangtonsAnt.Oblique.Wedge
