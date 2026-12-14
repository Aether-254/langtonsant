import TimeFour

/-!
# Separate temporal growth of every residue on both axes

Counts with multiplicity. This yields a polynomial deadline for a
specified number of visits, not positive lower time density.
-/

namespace LangtonsAnt.Picket.Time
open Mouth.Pocket.Ten (trace rangeSize)
open Mouth.Pocket.Ten.Track (seen)

noncomputable section

variable {s : State} {n T K M : Nat}

theorem mixed (s : State) (n : Nat) (j : Int) :
    n < charge (rangeSize s n) (mass Prod.fst j s n) ∧
    n < charge (rangeSize s n) (mass Prod.snd j s n) := by
  have hc := seen_cover s n
  refine ⟨time_cover hc j,?_⟩
  have hh := time_cover (hc.rotate .east) j
  rw [List.length_map] at hh
  unfold mass at hh
  rw [tally_rotation] at hh
  exact hh

theorem charge_mono {T' K' : Nat} (ht : T≤T') (hk : K≤K') :
    charge T K≤charge T' K' := by
  unfold charge
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_left (by omega) _)) (by omega)

def deadline (K M : Nat) := charge (861*K+817*(M+1)) K

theorem deadline_mono {K' M' : Nat} (hk : K≤K') (hm : M≤M') :
    deadline K M ≤ deadline K' M' := charge_mono (by omega) hk

theorem residue_deadline (s : State) (n : Nat) (j : Int) :
    n < deadline (mass Prod.fst j s n) (ink s n).length ∧
    n < deadline (mass Prod.snd j s n) (ink s n).length := by
  have ⟨hx,hy⟩ := residue_bound s n j
  have h₁ := Nat.le_trans hx (Nat.add_le_add_right
    (Nat.mul_le_mul_left 861 (mass_ge_hits Prod.fst j s n)) _)
  have h₂ := Nat.le_trans hy (Nat.add_le_add_right
    (Nat.mul_le_mul_left 861 (mass_ge_hits Prod.snd j s n)) _)
  have ⟨ht,hu⟩ := mixed s n j
  exact ⟨Nat.lt_of_lt_of_le ht (charge_mono h₁ (Nat.le_refl _)),
    Nat.lt_of_lt_of_le hu (charge_mono h₂ (Nat.le_refl _))⟩

set_option maxRecDepth 8192 in
theorem polynomial (K M : Nat) : deadline K M ≤ (5154*(K+M+1))^5 := by
  let T := 861*K+817*(M+1)
  let V := K+M+1
  have h₀ : 30*T+27 ≤ 25830*V := by unfold T V;omega
  have h₁ : 4*T+1 ≤ 3444*V := by unfold T V;omega
  have h₂ : K+(4*T+1) ≤ 3445*V := by unfold T V;omega
  calc
    _ ≤ 25830*V*(3444*V)^3*(3445*V) :=
      Nat.mul_le_mul (Nat.mul_le_mul h₀ (Nat.pow_le_pow_left h₁ _)) h₂
    _ = (25830*3444^3*3445)*V^5 := by
      rw [Nat.mul_pow, Nat.mul_mul_mul_comm 25830 V, Nat.mul_mul_mul_comm _ _ 3445 V]
      rw [Nat.mul_comm V (V^3)]
      rfl
    _ ≤ 5154^5*V^5 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := (Nat.mul_pow 5154 V 5).symm

/-- Prefix estimate with no support assumption. M is the number of
distinct initially black queried cells. Both K values count visits. -/
theorem fifth (s : State) (n : Nat) (j : Int) :
    n < (5154*(mass Prod.fst j s n+(ink s n).length+1))^5 ∧
    n < (5154*(mass Prod.snd j s n+(ink s n).length+1))^5 := by
  have ⟨hx,hy⟩ := residue_deadline s n j
  exact ⟨Nat.lt_of_lt_of_le hx (polynomial _ _),Nat.lt_of_lt_of_le hy (polynomial _ _)⟩

/-- Once the deadline is reached *every* class on both axes has
already received more than K visits, counted separately. -/
theorem uniform {seed : List Point} (hs : ∀ p, s.board p=true → p∈seed)
    (hn : deadline K seed.length≤n) :
    ∀ j : Int, K<mass Prod.fst j s n ∧ K<mass Prod.snd j s n := by
  intro j
  have ⟨hx,hy⟩ := residue_deadline s n j
  have hm := ink_le hs n
  constructor
  · exact Nat.lt_of_not_ge (fun h => Nat.not_lt_of_ge (Nat.le_trans (deadline_mono h hm) hn) hx)
  · exact Nat.lt_of_not_ge (fun h => Nat.not_lt_of_ge (Nat.le_trans (deadline_mono h hm) hn) hy)

theorem finite_growth (hf : FiniteSupport s.board) :
    ∃ M : Nat, ∀ K n : Nat, (5154*(K+M+1))^5≤n →
      ∀ j : Int, K<mass Prod.fst j s n ∧ K<mass Prod.snd j s n := by
  obtain ⟨seed,hs⟩ := hf
  exact ⟨seed.length,fun K n hn => uniform hs (Nat.le_trans (polynomial _ _) hn)⟩

end
end LangtonsAnt.Picket.Time
