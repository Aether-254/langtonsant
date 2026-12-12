import GapPlacement

namespace LangtonsAnt.Oblique
open Tilt DiagonalStrip

variable {s : State} {a b W T : Nat} {L : Int}

def Gap.Price (a b W : Nat) : Prop :=
  16*b ≤ W + (if a < b then 23 else 11)*delta a b + Nat.gcd (2*b) (delta a b)

theorem Gap.east_price (h : Tube s 0 a b L W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (he : EscapesEast s) :
    Price a b W := by
  let c := delta a b
  let q := decide (a < b)
  have heq (p : Point) : linear a b p = (b:Int)*weight p + shift q c*p.1 := by
    have hc : shift q c = (a:Int)-b := by
      unfold shift q c delta
      simp only [decide_eq_true_eq]
      split <;> omega
    simp only [linear,weight,hc,Int.mul_add,Int.sub_mul]
    omega
  have hs (t : Nat) :
      L ≤ (b:Int)*weight (run s t).pos + shift q c*(run s t).pos.1 ∧
      (b:Int)*weight (run s t).pos + shift q c*(run s t).pos.1 ≤ L+W := by
    rw [←heq]
    exact h t (Nat.zero_le _)
  have hv := east (by omega : 0 < (b:Int)) (Int.natCast_nonneg c) hf he
    (Test.not_standard_of_unequal h ha hb hn) hs
  rw [show 2*(b:Int)=((2*b:Nat):Int) by omega,Int.gcd_natCast_natCast] at hv
  unfold Price
  change 16*b ≤ W + (if a < b then 23 else 11)*c + Nat.gcd (2*b) c
  simp only [loss,q,decide_eq_true_eq] at hv
  split at hv <;> split <;> omega

theorem Tube.gap_price (h : Tube s T a b L W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) : Gap.Price a b W := by
  have ht : Tube (run s T) 0 a b L W := by
    intro i _
    rw [←run_add]
    exact h _ (by omega)
  have hs := finiteSupport_run _ hf T
  rcases (h.normalized ha hb).escapes with he | hw
  · exact Gap.east_price ht ha hb hn hs he
  · apply Gap.east_price (half_tube ht) ha hb hn (finiteSupport_rotate hs .south)
    intro x
    obtain ⟨N,hN⟩ := hw (-x)
    refine ⟨N,fun i hi => ?_⟩
    rw [rotate_run]
    change x < -(run (run s T) i).pos.1
    have := hN i hi
    omega

theorem Gap.Price.inward (h : Price a b W) (hn : a ≠ b) :
    16*min a b ≤ W + (if a < b then 8 else 12)*delta a b := by
  have hg := Nat.gcd_le_right (2*b) (by unfold delta; omega : 0 < delta a b)
  unfold Price at h
  split at h <;> split <;> unfold delta at * <;> omega

end LangtonsAnt.Oblique
