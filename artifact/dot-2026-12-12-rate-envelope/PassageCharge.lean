import PassageAccounts

/-!
# A tunable fourfold depth bound

For depth k use a shelf parameter independent of the stopping depth.
The loss for expired shelves *and* surviving short words is then small
enough to be paid by the endpoint correction of the next depth.
-/
namespace LangtonsAnt.FinitePassage
open Catalogue

def chargeSize (k : Nat) : Nat := 8*k*k

def chargeThreshold (k : Nat) : Nat := deadline (chargeSize k) (k-1)

private theorem charge_large {k : Nat} (hk : 0<k) :
    k ≤ chargeSize k ∧ 4*(k+1)*(2*k)*(4*k) ≤ chargeSize k*chargeSize k := by
  have hp := Nat.le_mul_of_pos_right k hk
  constructor
  · unfold chargeSize
    rw [Nat.mul_assoc]; omega
  · have h : k+1 ≤ 2*k*k := by rw [Nat.mul_assoc];omega
    calc
      _ ≤ 4*(2*k*k)*(2*k)*(4*k) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))
      _ = _ := by
        unfold chargeSize
        rw [show 8=4*2 by decide]
        ac_rfl

private theorem charge_absorb {k N R u v : Nat}
    (hk : 0<k) (hN : chargeThreshold k ≤ N)
    (hu : chargeSize k*chargeSize k*u ≤ k*N)
    (hv : v ≤ k*capacity (chargeSize k) (k-1))
    (hr : (4*k+2)*R ≤ N+1+4*(k+1)*(u+v)) : 4*k*R ≤ N := by
  let C := chargeSize k
  have hv' : C*C*v ≤ k*N := by
    refine Nat.le_trans (Nat.mul_le_mul_left (C*C) hv) ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hN
  have hb : C*C*(u+v) ≤ 2*k*N := by
    rw [Nat.mul_add,Nat.mul_assoc 2]
    change C*C*u ≤ _ at hu
    omega
  by_cases h : 4*k*R ≤ N
  · exact h
  have hp : 0<C := Nat.lt_of_lt_of_le hk (charge_large hk).1
  have hh : 4*(k+1)*(u+v) ≤ R := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp hp)
    rw [Nat.mul_left_comm]
    calc
      _ ≤ 4*(k+1)*(2*k*N) := Nat.mul_le_mul_left _ hb
      _ ≤ 4*(k+1)*(2*k*(4*k*R)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = 4*(k+1)*(2*k)*(4*k)*R := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (charge_large hk).2
  rw [Nat.add_mul] at hr
  have hr' : R≠0 := by intro hz; simp [hz] at h
  omega

/-- All records in a prefix with no passage collision satisfy the
fourfold bound at every depth whose threshold is below the horizon. -/
theorem charge_reach {s : State} {A : Int} {N i k : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hd : DistinctThrough s A N) (hi : i≤N) (hN : chargeThreshold k ≤ N) :
    4*k*reach s A i ≤ N := by
  by_cases hk : k=0
  · simp [hk]
  have hp : 0<k := by omega
  obtain ⟨u,v,hu,hv,hr⟩ := reach_accounts h₀ hw hd hi (charge_large hp).1
  exact charge_absorb hp hN hu hv hr

end LangtonsAnt.FinitePassage

#print axioms LangtonsAnt.FinitePassage.charge_reach
