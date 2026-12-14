import FluxRotation

/-!
# Quantitative leakage, uniform over offsets and admissible normals
-/

namespace LangtonsAnt.NearAxis.Flux
open Mouth.Pocket.Ten (rangeSize range_grows range_mono)

variable {a b L U : Int} {s : State} {r d C M : Nat}

private theorem absorb {S K P T : Nat} (hx : (P+1)*r<d)
    (hP : P≤d) (hs : (d+1)*(r*T)+T≤S)
    (hb : S≤(P+1)*K+T) : r*S≤d*K := by
  have h₀ : r*T≤K := by
    apply Nat.le_of_not_gt
    intro he
    have hm := Nat.mul_lt_mul_of_pos_left he (show 0<d+1 by omega)
    have hu := Nat.mul_le_mul_right K (show P+1≤d+1 by omega)
    omega
  calc
    _ ≤ r*((P+1)*K+T) := Nat.mul_le_mul_left _ hb
    _ = (P+1)*r*K+r*T := by rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm r (P+1)]
    _ ≤ (P+1)*r*K+K := Nat.add_le_add_left h₀ _
    _ = ((P+1)*r+1)*K := by rw [Nat.succ_mul ((P+1)*r)]
    _ ≤ _ := Nat.mul_le_mul_right _ hx

private theorem price_le (hr : 0<r) (hx : (price a b+1)*r<d) : price a b≤d := by
  have := Nat.mul_le_mul_left (price a b+1) hr
  rw [Nat.mul_one] at this
  omega

/-- All boards, counting exterior sites together with initially black
interior sites. Both sets are restricted to actual queries and disjoint. -/
theorem robust_density (s : State) (r d : Nat) :
    ∃ N, ∀ n≥N, ∀ a b L U : Int, 0<major a b → U-L<envelope (major a b) (minor a b) →
      (price a b+1)*r<d → r*rangeSize s n ≤
        d*((exterior a b L U s n).length+(ink a b L U s n).length) := by
  by_cases hr : 0<r
  · let T := d*2+33
    obtain ⟨N,hN⟩ := range_grows s ((d+1)*(r*T)+T)
    refine ⟨N,?_⟩
    intro n hn a b L U h hw hx
    have hp := price_le hr hx
    apply absorb hx hp (Nat.le_trans hN (range_mono s hn))
    have hh := adaptive_bound s n h hw
    have := Nat.mul_le_mul_right 2 hp
    rw [Nat.mul_add _ _ 2] at hh
    rw [Nat.succ_mul]
    unfold T
    omega
  · refine ⟨0,?_⟩
    intro n _ a b L U _ _ _
    rw [show r=0 by omega,Nat.zero_mul]
    exact Nat.zero_le _

/-- A common bound on queried interior ink suffices for the exterior-only
fraction. The bound is only needed for strips eligible for the estimate. -/
theorem density_of_bounded_ink (r d : Nat)
    (hi : ∀ n, ∀ a b L U : Int, 0<major a b → U-L<envelope (major a b) (minor a b) →
      (price a b+1)*r<d → (ink a b L U s n).length≤M) :
    ∃ N, ∀ n≥N, ∀ a b L U : Int, 0<major a b → U-L<envelope (major a b) (minor a b) →
      (price a b+1)*r<d → r*rangeSize s n ≤ d*(exterior a b L U s n).length := by
  by_cases hr : 0<r
  · let T := d*(M+2)+33
    obtain ⟨N,hN⟩ := range_grows s ((d+1)*(r*T)+T)
    refine ⟨N,?_⟩
    intro n hn a b L U h hw hx
    have hp := price_le hr hx
    apply absorb hx hp (Nat.le_trans hN (range_mono s hn))
    have hh := adaptive_bound s n h hw
    have hm := Nat.mul_le_mul hp (Nat.add_le_add_right (hi n a b L U h hw hx) 2)
    rw [Nat.add_assoc (exterior a b L U s n).length, Nat.mul_add] at hh
    rw [Nat.succ_mul]
    unfold T
    omega
  · refine ⟨0,?_⟩
    intro n _ a b L U _ _ _
    rw [show r=0 by omega,Nat.zero_mul]
    exact Nat.zero_le _

/-- No direction, scale, width, or location need be fixed in advance.
Only the requested rational lower bound r/d is fixed before N. -/
theorem support_density (hf : FiniteSupport s.board) (r d : Nat) :
    ∃ N, ∀ n≥N, ∀ a b L U : Int, 0<major a b → U-L<envelope (major a b) (minor a b) →
      (price a b+1)*r<d → r*rangeSize s n ≤ d*(exterior a b L U s n).length := by
  obtain ⟨seed,hs⟩ := hf
  exact density_of_bounded_ink (M:=seed.length) r d (fun n a b L U _ _ _ =>
    ink_le hs a b L U n)

theorem divergence (hf : FiniteSupport s.board) (C K : Nat) :
    ∃ N, ∀ n≥N, ∀ a b L U : Int, 0<major a b → U-L<envelope (major a b) (minor a b) →
      price a b≤C → K<(exterior a b L U s n).length := by
  obtain ⟨seed,hs⟩ := hf
  obtain ⟨N,hN⟩ := range_grows s (C*(K+seed.length+2)+33+K+1)
  refine ⟨N,?_⟩
  intro n hn a b L U h hw hp
  apply Nat.lt_of_not_ge
  intro ht
  have := Nat.le_trans hN (range_mono s hn)
  have := adaptive_bound s n h hw
  have := Nat.mul_le_mul hp (Nat.add_le_add_right (Nat.add_le_add ht (ink_le hs a b L U n)) 2)
  omega

end LangtonsAnt.NearAxis.Flux
