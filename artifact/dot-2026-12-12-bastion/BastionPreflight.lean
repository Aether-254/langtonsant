import BastionPrice
import WedgeCertified

namespace LangtonsAnt.Oblique

variable {s : State} {a b W T : Nat} {B : Int}

theorem Bastion.combined (hb : 0 < b) (hab : b < a)
    (hh : Bastion.Price a b W) (hw : Wedge.Price a b W) :
    117*b ≤ 8*W ∧ (3*W < 44*b → ∃ m : Nat, a=9*m ∧ b=8*m ∧ 117*m ≤ W ∧ W < 118*m) := by
  have hc := Nat.gcd_le_right (2*a) (by omega : 0 < a-b)
  have hc' := Nat.gcd_le_right (2*b) (by omega : 0 < a-b)
  unfold Bastion.Price at hh
  unfold Wedge.Price at hw
  refine ⟨by omega,fun h => ?_⟩
  have hs := Tilt.gap_half (a := a) (b := b) (by omega)
  unfold Tilt.gap Tilt.delta at hs
  rw [Nat.max_eq_left (by omega : b ≤ a),Nat.min_eq_right (by omega : b ≤ a)] at hs
  have he : Nat.gcd (2*a) (a-b) = a-b := by omega
  have hd : (a-b) ∣ 2*a := by
    have hd' := Nat.gcd_dvd_left (2*a) (a-b)
    rwa [he] at hd'
  have ha : 18*(a-b) ≤ 2*a := by
    have hv := Nat.le_of_dvd (by omega : 0 < 2*a-17*(a-b))
      (Nat.dvd_sub hd (Nat.dvd_mul_left _ 17))
    omega
  have hq : 2*a = 18*(a-b) := by
    by_cases hx : 2*a = 18*(a-b)
    · exact hx
    have hv := Nat.le_of_dvd (by omega : 0 < 2*a-18*(a-b))
      (Nat.dvd_sub hd (Nat.dvd_mul_left _ 18))
    omega
  exact ⟨a-b,by omega,by omega,by omega,by omega⟩

theorem Tube.bastion_of
    (hs : Bastion.Safe Mirror.Verified.budget
      (WidthTen.RowAt Mirror.Verified.rows Mirror.Verified.size))
    (h : Tube s T a b B W) (hb : 0 < b) (hab : b < a)
    (hf : FiniteSupport s.board) :
    117*b ≤ 8*W ∧ (3*W < 44*b → ∃ m : Nat, a=9*m ∧ b=8*m ∧ 117*m ≤ W ∧ W < 118*m) :=
  Bastion.combined hb hab
    (Bastion.price (Wall.timed_of_chunks (by decide) Mirror.Verified.allChunks) Wall.South.safe
      hs Mirror.Verified.checkedTable h hb hab hf) (h.wedge_price hb hab hf)

end LangtonsAnt.Oblique
