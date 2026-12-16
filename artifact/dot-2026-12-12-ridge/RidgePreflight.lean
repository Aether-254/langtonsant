import RidgePrice
import PinnaclePreflight

/-! Below 103/7 the gcd loss must equal the entire step. Its
divisibility then leaves just three primitive slope/span pairs. -/
namespace LangtonsAnt.Oblique.Ridge

variable {a b W : Nat}

private theorem gap_eq (hab : b < a) :
    Nat.gcd (2*b) (a-b) = Nat.gcd (2*a) (a-b) := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    rw [show 2*a = 2*b+2*(a-b) by omega]
    exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.dvd_trans
      (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_left _ 2))
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    rw [show 2*b = 2*a-2*(a-b) by omega]
    exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.dvd_trans
      (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_left _ 2))

private theorem step {d x : Nat} (hd : d ∣ x) (k : Nat) : x ≤ k*d ∨ k*d+d ≤ x := by
  by_cases h : x ≤ k*d
  · exact .inl h
  · have hv := Nat.le_of_dvd (by omega : 0 < x-k*d) (Nat.dvd_sub hd (Nat.dvd_mul_left d k))
    omega

theorem shallow (hab : a < b) (hp : Pinnacle.Price a b W)
    (hg : Gap.Price a b W) (hr : Crown.Price a b W) (hw : 7*W < 103*a) :
    (∃ m : Nat, a=6*m ∧ b=7*m ∧ 88*m ≤ W ∧ W < 89*m) ∨
    (∃ m : Nat, a=9*m ∧ b=11*m ∧ 132*m ≤ W ∧ W < 133*m) := by
  have hc := Nat.gcd_le_right (2*b) (by omega : 0 < b-a)
  have hh := Tilt.gap_half (a:=a) (b:=b) (by omega)
  unfold Tilt.gap Tilt.delta at hh
  rw [Nat.max_eq_right (by omega : a ≤ b),Nat.min_eq_left (by omega : a ≤ b)] at hh
  unfold Pinnacle.Price at hp
  unfold Gap.Price Tilt.delta at hg
  rw [ite_eq_left hab,Nat.max_eq_right (by omega : a ≤ b),
    Nat.min_eq_left (by omega : a ≤ b)] at hg
  unfold Crown.Price at hr
  dsimp only at hr
  have he : Nat.gcd (2*b) (b-a)=b-a := by omega
  have hd := Nat.gcd_dvd_left (2*b) (b-a)
  rw [he] at hd
  by_cases ht : 5*(b-a) ≤ a
  · have hv := step hd 13
    have hv' := step hd 14
    exact .inl ⟨b-a,by omega,by omega,by omega,by omega⟩
  · have hv := step hd 10
    have hv' := step hd 11
    exact .inr ⟨a-4*(b-a),by omega,by omega,by omega,by omega⟩

theorem steep (hab : b < a) (hb : Bastion.Price a b W)
    (hr : Price a b W) (hw : 7*W < 103*b) :
    ∃ m : Nat, a=17*m ∧ b=15*m ∧ 220*m ≤ W ∧ W < 221*m := by
  have hc := Nat.gcd_le_right (2*a) (by omega : 0 < a-b)
  have hh := Tilt.gap_half (a:=a) (b:=b) (by omega)
  unfold Tilt.gap Tilt.delta at hh
  rw [Nat.max_eq_left (by omega : b ≤ a),Nat.min_eq_right (by omega : b ≤ a)] at hh
  unfold Price at hr
  rw [gap_eq hab] at hr
  unfold Bastion.Price at hb
  have he : Nat.gcd (2*a) (a-b)=a-b := by omega
  have hd := Nat.gcd_dvd_left (2*a) (a-b)
  rw [he] at hd
  have hv := step hd 16
  have hv' := step hd 17
  exact ⟨8*(a-b)-b,by omega,by omega,by omega,by omega⟩

end LangtonsAnt.Oblique.Ridge
