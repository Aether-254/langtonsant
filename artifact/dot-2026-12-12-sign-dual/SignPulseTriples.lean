import SignPulseOffsets

/-!
# Width of a collision class

No class contains more than three phases. Only three relative
spacings allow a triple, and we give its three inputs explicitly.
-/

namespace LangtonsAnt.SignTrace.Pulse.Decode

def Triple (q : Nat) : Prop := q=0 ∨ q=19 ∨ q=85

instance (q : Nat) : Decidable (Triple q) := by unfold Triple;infer_instance

def first (q : Nat) := if q=85 then 33 else 14

variable {i j g : Nat}

theorem between_flat (h : i<j) (hj : j<104) (he : lag i=lag j)
    (k : Nat) (hl : i≤k) (hu : k<j) : Flat k := by
  have ha := side i
  have hb := side j
  rw [Nat.mod_eq_of_lt (by omega : i<104)] at ha
  rw [Nat.mod_eq_of_lt hj] at hb
  have hs : j≤32 ∨ 32<i := by omega
  have h₀ := monotone hl (by omega) (by omega)
  have h₁ := monotone (Nat.le_of_lt hu) hj (by omega)
  exact (collision hu hj (by omega)).1

theorem narrow (h : i<j) (hj : j<104) (he : lag i=lag j) :
    j≤i+2 ∧ (i+1<j → i=14 ∨ i=33) := by
  have hh := between_flat h hj he
  by_cases he : i+1<j
  · have h₀ := hh i (by omega) h
    have h₁ := hh _ (by omega) he
    unfold Flat at h₀ h₁
    have h₂ : i=14 ∨ i=33 := by omega
    refine ⟨?_,fun _ => h₂⟩
    by_cases hl : i+2<j
    · have hf := hh _ (by omega) hl
      unfold Flat at hf
      omega
    omega
  omega

theorem triple_of_gap (h : i+1<j) (hj : j<104) (he : PairEq g i j) :
    Triple (g%104) := by
  have h₀ : i<j := by omega
  have hi := (narrow h₀ hj he.1).2 h
  have hl := interval h₀ hj he.1
  have he' := he.2
  rw [←mod_lag (i+g),←mod_lag (j+g)] at he'
  have hp : (i+g)%104<(j+g)%104 := by
    by_cases hh : (j+g)%104<(i+g)%104
    · have hu := interval hh (by omega) he'.symm
      omega
    omega
  have hu := interval hp (by omega) he'
  have hf := (narrow hp (by omega) he').2 (by omega)
  unfold Triple
  omega

theorem triple_clash (h : Triple (g%104)) :
    first (g%104)+2<104 ∧ PairEq g (first (g%104)) (first (g%104)+1) ∧
      PairEq g (first (g%104)+1) (first (g%104)+2) := by
  rw [adjacent_pair,show first (g%104)+2=first (g%104)+1+1 by omega,adjacent_pair]
  unfold first Triple Flat at *
  split <;> omega

end LangtonsAnt.SignTrace.Pulse.Decode
