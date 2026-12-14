import PinnaclePrice
import WedgeCertified

namespace LangtonsAnt.Oblique

open WidthTen
variable {s : State} {a b W T : Nat} {B : Int}

theorem Pinnacle.combined (hab : a < b) (hp : Pinnacle.Price a b W)
    (hg : Gap.Price a b W) (hc : Crown.Price a b W) :
    44*a ≤ 3*W ∧ (3*W ≤ 44*a →
      (∃ m : Nat, a=6*m ∧ b=7*m ∧ W=88*m) ∨
      (∃ m : Nat, a=9*m ∧ b=11*m ∧ W=132*m)) := by
  have h := Nat.gcd_le_right (2*b) (by omega : 0 < b-a)
  have hv := hg.inward (by omega)
  rw [ite_eq_left hab] at hv
  unfold Tilt.delta at hv
  unfold Pinnacle.Price at hp
  unfold Crown.Price at hc
  dsimp only at hc
  refine ⟨by omega,fun _ => ?_⟩
  by_cases he : 5*(b-a) ≤ a
  · exact .inl ⟨b-a,by omega,by omega,by omega⟩
  · exact .inr ⟨a-4*(b-a),by omega,by omega,by omega⟩

variable {D : Row → Prop} {k : Nat}

theorem Tube.shallow_pinnacle_of (hr : Roster D) (htm : TimedRight D k)
    (hs : Pinnacle.Safe k D) (h : Tube s T a b B W) (ha : 0 < a)
    (hab : a < b) (hf : FiniteSupport s.board) :
    44*a ≤ 3*W ∧ (3*W ≤ 44*a →
      (∃ m : Nat, a=6*m ∧ b=7*m ∧ W=88*m) ∨
      (∃ m : Nat, a=9*m ∧ b=11*m ∧ W=132*m)) :=
  Pinnacle.combined hab (Pinnacle.price hr htm hs Wall.gates.pale h ha hab hf)
    (h.gap_price ha (by omega) (by omega) hf) (h.crown_price ha hab hf)

theorem Tube.pinnacle_of (hr : Roster D) (htm : TimedRight D k)
    (hs : Pinnacle.Safe k D) (h : Tube s T a b B W) (ha : 0 < a)
    (hb : 0 < b) (hn : a ≠ b) (hf : FiniteSupport s.board) :
    218*min a b ≤ 15*W ∧ (15*W ≤ 218*min a b →
      ∃ m : Nat, a=17*m ∧ b=15*m ∧ W=218*m) := by
  by_cases hab : a < b
  · have := (h.shallow_pinnacle_of hr htm hs ha hab hf).1
    omega
  · rw [Nat.min_eq_right (by omega : b ≤ a)]
    exact h.steep_wedge hb (by omega) hf

end LangtonsAnt.Oblique
