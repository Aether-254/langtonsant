import RelayPair

/-!
# A threshold forces positive-frequency transitions across each cut

Apply the adaptive strict improvement to the separate sides, then
cancel the original slope. Both estimates hold on a single window;
the window need not meet the threshold on all its prefixes.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive.Relay
open Phase (inside)
noncomputable section

variable {A P Q : List Point} {s : State} {n m a b K V c : Nat}

def gain (b K : Nat) := b*stepSize b K-K
def toll (m a b K : Nat) := a*quota m b K*stepSize b K

theorem gain_pos (hb : 0<b) (K : Nat) : 0<gain b K :=
  Nat.sub_pos_of_lt (step_le hb K)

theorem compare (hb : 0<b) (hn : b*n≤a*V)
    (h : coeff m a b K*V ≤ b*quota m b K*n + b*quota m b K*stepSize b K*c) :
    gain b K*n ≤ toll m a b K*c := by
  have ht := Nat.le_trans (Nat.mul_le_mul_left (coeff m a b K) hn)
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_left_comm _ _ _)) (Nat.mul_le_mul_left a h))
  unfold coeff at ht
  rw [Nat.add_mul,Nat.mul_add] at ht
  rw [show a*quota m b K*(b*n)=a*(b*quota m b K*n) by ac_rfl] at ht
  have he := Nat.le_of_add_le_add_left ht
  apply Nat.le_of_mul_le_mul_left _ hb
  rw [gain,toll,Nat.mul_left_comm b (b*stepSize b K-K)]
  exact Nat.le_trans he (Nat.le_of_eq (by ac_rfl))

theorem side (hv : Valid m a b K) (hb : 0<b) (hp : P.length≤m) :
    Bound P (coeff m a b K) (b*quota m b K) (b*quota m b K*stepSize b K) :=
  fun t n => hv.strong hb t hp n

theorem directed_freq (hv : Valid m a b K) (hb : 0<b)
    (ha : Part A P Q) (hp : P.length≤m) (hq : Q.length≤m)
    (hn : b*n ≤ a*inside A s n) :
    gain b K*n ≤ toll m a b K*(2*(freq A P Q (2*stepSize b K) s n+1)) := by
  have ht := directed (d:=2*stepSize b K) ha (side hv hb hp) (side hv hb hq)
    (by rw [Nat.mul_left_comm,Nat.two_mul]; exact Nat.le_refl _) s n
  apply compare hb hn
  rw [←Nat.mul_assoc _ 2,Nat.mul_two]
  exact ht

theorem both_freq (hv : Valid m a b K) (hb : 0<b)
    (ha : Part A P Q) (hp : P.length≤m) (hq : Q.length≤m)
    (hn : b*n ≤ a*inside A s n) :
    gain b K*n ≤ toll m a b K*(both A P Q (stepSize b K) s n+1) :=
  compare hb hn (undirected ha (side hv hb hp) (side hv hb hq) (Nat.le_refl _) s n)

theorem contact (hv : Valid m a b K) (hb : 0<b)
    (ha : Part A P Q) (hp : P.length≤m) (hq : Q.length≤m)
    (hn : b*n ≤ a*inside A s n) (hl : 2*toll m a b K<gain b K*n) :
    ∃ i j, j<n ∧ j≤i+2*stepSize b K ∧ Arrow A P Q s i j := by
  apply freq_pos
  apply Nat.lt_of_not_ge
  intro he
  have ht := directed_freq hv hb ha hp hq hn
  rw [show freq A P Q (2*stepSize b K) s n=0 by omega,
    Nat.zero_add,Nat.mul_one,Nat.mul_comm _ 2] at ht
  omega

theorem cross (hv : Valid m a b K) (hb : 0<b)
    (ha : Part A P Q) (hp : P.length≤m) (hq : Q.length≤m)
    (hn : b*n ≤ a*inside A s n) (hl : toll m a b K<gain b K*n) :
    ∃ i j, j<n ∧ j≤i+stepSize b K ∧ (Arrow A P Q s i j ∨ Arrow A Q P s i j) := by
  have ht := both_freq hv hb ha hp hq hn
  have he : 0<both A P Q (stepSize b K) s n := by
    apply Nat.lt_of_not_ge
    intro hz
    rw [show both A P Q (stepSize b K) s n=0 by omega,Nat.zero_add,Nat.mul_one] at ht
    omega
  unfold both at he
  by_cases hd : 0<freq A P Q (stepSize b K) s n
  · obtain ⟨i,j,hj,hi,hw⟩ := freq_pos hd
    exact ⟨i,j,hj,hi,Or.inl hw⟩
  · obtain ⟨i,j,hj,hi,hw⟩ := freq_pos (by omega : 0<freq A Q P (stepSize b K) s n)
    exact ⟨i,j,hj,hi,Or.inr hw⟩

end
end LangtonsAnt.RangePower.Root.Adaptive.Relay
