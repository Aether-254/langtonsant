import PeakCorner

/-!
# Multiplicative occupation from two bounded sides

`weight` is a product over d rows. The factor from the row containing the
query is raised to 2^(d−1); that from the last interior row to 1. Counts
on the boundary may be nonzero. In particular, nothing requires a complete
quiet row or ray, let alone confinement to a half-plane.
-/
namespace LangtonsAnt.Occupation

/-- A local product of row budgets. -/
def weight (s : State) (x y : Int) (w n K : Nat) : Nat → Nat
  | 0 => 1
  | d+1 => (K+20*segment s x y n w)^(2^d) * weight s x (y+1) w n K d

theorem staircase {s : State} {n w K : Nat} {x : Int}
    (hk : 1 ≤ K) (y : Int) (d : Nat)
    (hc : ∀ z, x ≤ z → z ≤ x+w → hits s z (y+d) n ≤ K)
    (he : ∀ i : Nat, i < d → hits s (x+w) (y+i) n ≤ K)
    (z : Int) (hl : x ≤ z) (hr : z ≤ x+w) :
    max K (hits s z y n) ^ (2^d) ≤ weight s x y w n K d * K := by
  induction d generalizing y z with
  | zero =>
    have hu := hc z hl hr
    rw [show y+((0 : Nat) : Int) = y by omega] at hu
    rw [weight,Nat.one_mul,Nat.pow_zero,Nat.pow_one]
    omega
  | succ d ih =>
    obtain ⟨u,ha,hb,hu⟩ := segment_peak s x (y+1) n w
    have hbott : hits s (x+w) y n ≤ K := by simpa using he 0 (by omega)
    have ht := corner_square hk (Nat.le_max_left K (hits s u (y+1) n)) hbott
      (fun v hv hw => Nat.le_trans (hu v hv hw) (Nat.le_max_right _ _)) z hl hr
    have hh := ih (y+1) (by
      intro v hv hw
      rw [show y+1+d = y+((d+1 : Nat) : Int) by omega]
      exact hc v hv hw) (by
      intro i hi
      rw [show y+1+i = y+((i+1 : Nat) : Int) by omega]
      exact he (i+1) (by omega)) u ha hb
    rw [Nat.pow_succ,Nat.pow_mul',weight]
    apply Nat.le_trans (Nat.pow_le_pow_left ht (2^d))
    rw [Nat.mul_pow,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hh

theorem weight_bound {s : State} {n w K R : Nat} {x : Int}
    (y : Int) (d : Nat)
    (h : ∀ i : Nat, i < d → segment s x (y+i) n w ≤ R) :
    weight s x y w n K d ≤ (K+20*R)^(2^d-1) := by
  induction d generalizing y with
  | zero => simp [weight]
  | succ d ih =>
    have h₀ : segment s x y n w ≤ R := by simpa using h 0 (by omega)
    have h₁ := ih (y+1) (by
      intro i hi
      rw [show y+1+i = y+((i+1 : Nat) : Int) by omega]
      exact h (i+1) (by omega))
    have hp : 1 ≤ 2^d := Nat.one_le_pow d 2 (by decide)
    rw [weight,show 2^(d+1)-1 = 2^d + (2^d-1) by rw [Nat.pow_succ];omega,Nat.pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) h₁

theorem corner_budget {s : State} {n w K R : Nat} {x y : Int} {d : Nat}
    (hk : 1 ≤ K)
    (hc : ∀ z, x ≤ z → z ≤ x+w → hits s z (y+d) n ≤ K)
    (he : ∀ i : Nat, i < d → hits s (x+w) (y+i) n ≤ K)
    (h : ∀ i : Nat, i < d → segment s x (y+i) n w ≤ R) :
    max K (hits s x y n) ^ (2^d) ≤ (K+20*R)^(2^d-1)*K := by
  exact Nat.le_trans (staircase hk y d hc he x (Int.le_refl _) (by omega))
    (Nat.mul_le_mul_right _ (weight_bound y d h))

theorem rim_power (s : State) (x y : Int) (n w K d : Nat)
    (hk : 1 ≤ K)
    (hc : ∀ z, x ≤ z → z ≤ x+w → hits s z (y+d) n ≤ K)
    (he : ∀ i : Nat, i < d → hits s (x+w) (y+i) n ≤ K) :
    hits s x y n ^ (2^d) ≤ (K+20*n)^(2^d-1)*K := by
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_max_right K _) _)
    (corner_budget hk hc he (fun _ _ => segment_le _ _ _ _ _))

end LangtonsAnt.Occupation
