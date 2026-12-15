import PascalDyadic

/-!
# A square bound for the terminal weight

For an a by b rectangle, either orientation of a last outward step
is bounded by max(a,b) · paths(a,b) · 4^min(a,b). Its binary exponent
is at most five times the geometric mean, squared here to stay integral.
-/

namespace LangtonsAnt.RangePower.Pascal

private theorem rectangle {L H a b : Nat} (hl : L*b≤a) (hh : a≤H*b) :
    a*a + (L*H)*(b*b) ≤ (L+H)*(a*b) := by
  have h := Nat.mul_le_mul_left (a-L*b) hh
  have hs := Nat.mul_le_mul_right (H*b) hl
  rw [Nat.sub_mul,Nat.sub_mul] at h
  rw [Nat.add_mul, Nat.mul_mul_mul_comm L H, ←Nat.mul_assoc L a b,
      Nat.mul_right_comm L a, Nat.mul_left_comm H]
  omega

private theorem sq (a b r : Nat) :
    (a+r*b)^2 = a*a + (2*r)*(a*b) + (r*r)*(b*b) := by
  rw [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_add]
  rw [show a*(r*b)=r*(a*b) by ac_rfl,show r*b*a=r*(a*b) by ac_rfl,
    Nat.mul_mul_mul_comm r b r b,Nat.mul_assoc 2 r]
  omega

private theorem low_square {a b j : Nat} (_hb : 0<b) (h₁ : 2^j*b≤a)
    (h₂ : a<2^(j+1)*b) (hj : j≤2) :
    (a+4*b+j)^2 ≤ 25*(a*b) := by
  match j with
  | 0 =>
    have h := rectangle (L:=1) (H:=16) (a:=a) (b:=b) (by omega) (by omega)
    rw [Nat.add_zero,sq];omega
  | 1 =>
    have h := rectangle (L:=2) (H:=13) (a:=a) (b:=b) (by omega) (by omega)
    apply Nat.le_trans (Nat.pow_le_pow_left (by omega : a+4*b+1≤a+5*b) 2)
    rw [sq];omega
  | 2 =>
    have h := rectangle (L:=4) (H:=9) (a:=a) (b:=b) (by omega) (by omega)
    apply Nat.le_trans (Nat.pow_le_pow_left (by omega : a+4*b+2≤a+6*b) 2)
    rw [sq];omega
  | _+3 => omega

private theorem high_square (j : Nat) (hj : 3≤j) : (2*j+7)^2 ≤ 25*2^j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : j=2
    · rw [h];decide
    have ht := ih (by omega)
    have hh := Nat.le_mul_of_pos_left j (by omega : 0<j)
    rw [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_mul_mul_comm 2 j 2 j,
      Nat.mul_assoc 2 j 7,Nat.mul_comm j 7] at ht
    rw [show 2*(j+1)+7=2*j+9 by omega,Nat.pow_two,Nat.add_mul,Nat.mul_add,
      Nat.mul_mul_mul_comm 2 j 2 j,Nat.mul_assoc 2 j 9,Nat.mul_comm j 9,Nat.pow_succ]
    omega

private theorem index (a b : Nat) (hb : 0<b) (ha : b≤a) :
    ∃ j, 2^j*b≤a ∧ a<2^(j+1)*b := by
  let j := (a/b).log2
  have ht : a/b ≠ 0 := Nat.ne_of_gt (Nat.div_pos ha hb)
  exact ⟨j,(Nat.le_div_iff_mul_le hb).mp ((Nat.le_log2 ht).mp (Nat.le_refl _)),
    Nat.lt_mul_of_div_lt ((Nat.log2_lt ht).mp (Nat.lt_succ_self _)) hb⟩

private theorem multiplier {a b j : Nat} (hb : 0<b) (ha : a<2^(j+1)*b) :
    a≤2^(j+b) := by
  have h : 2*b≤2^b := by
    clear ha
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases he : b=0
      · rw [he];decide
      have hh := ih (by omega)
      rw [Nat.pow_succ];omega
  rw [Nat.pow_succ,Nat.mul_assoc] at ha
  rw [Nat.pow_add]
  exact Nat.le_trans (Nat.le_of_lt ha) (Nat.mul_le_mul_left _ h)

def envelope (a b : Nat) := max a b * paths a b * 2^(2*min a b)

theorem entropy_half (a b : Nat) (hb : 0<b) (ha : b≤a) :
    ∃ e, envelope a b ≤ 2^e ∧ e^2≤25*(a*b) := by
  obtain ⟨j,h₁,h₂⟩ := index a b hb ha
  have hm := multiplier hb h₂
  rw [envelope,Nat.max_eq_left ha,Nat.min_eq_right ha]
  by_cases hj : j≤2
  · refine ⟨a+4*b+j,?_,low_square hb h₁ h₂ hj⟩
    have hh := Nat.mul_le_mul_right (2^(2*b)) (Nat.mul_le_mul hm (crude a b))
    rw [←Nat.pow_add,←Nat.pow_add,show j+b+(a+b)+2*b=a+4*b+j by omega] at hh
    exact hh
  · refine ⟨(2*j+7)*b,?_,?_⟩
    · have hh := Nat.mul_le_mul_right (2^(2*b)) (Nat.mul_le_mul hm (dyadic a b j (by omega)))
      rw [←Nat.pow_add,←Nat.pow_add] at hh
      have ht := Nat.le_mul_of_pos_right j hb
      apply Nat.le_trans hh (Nat.pow_le_pow_right (by decide) _)
      rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc];omega
    · rw [Nat.mul_pow,Nat.pow_two b]
      have hh := Nat.mul_le_mul_right (b*b) (high_square j (by omega))
      rw [Nat.mul_assoc,←Nat.mul_assoc (2^j)] at hh
      exact Nat.le_trans hh (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₁))

theorem entropy (a b : Nat) (ha : 0<a) (hb : 0<b) :
    ∃ e, envelope a b ≤ 2^e ∧ e^2≤25*(a*b) := by
  by_cases h : b≤a
  · exact entropy_half a b hb h
  have hs : envelope a b = envelope b a := by
    rw [envelope,envelope,Nat.max_comm,symmetry a b,Nat.min_comm]
  rw [hs,Nat.mul_comm a b]
  exact entropy_half b a ha (by omega)

end LangtonsAnt.RangePower.Pascal
