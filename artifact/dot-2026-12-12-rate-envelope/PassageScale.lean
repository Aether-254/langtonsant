import PassageCharge

/-!
# Solving the shelf threshold explicitly

Write L = floor(log₂ floor(log₂ N)).  A depth of
L − floor(log₂(floor(log₂ L)+3)) − 2 suffices.  This loses only a
fourth iterated logarithm of the horizon, rather than half the depth.
All uses of subtraction below are natural-number subtraction.
-/
namespace LangtonsAnt.FinitePassage

def depthAt (L : Nat) : Nat := L-(L.log2+3).log2-2

private theorem charge_base {k L : Nat} (hk : 0<k) (hl : k≤L) :
    2*(chargeSize k*chargeSize k)+1 ≤ 2^(2^((L.log2+3).log2+3)) := by
  have hl' : L<2^(L.log2+1) := (Nat.log2_lt (by omega)).mp (by omega)
  have hk' := Nat.pow_lt_pow_left (Nat.lt_of_le_of_lt hl hl') (show 4≠0 by decide)
  have hj : L.log2+3 < 2^((L.log2+3).log2+1) :=
    (Nat.log2_lt (by omega)).mp (by omega)
  have he : 2*(chargeSize k*chargeSize k) = 2^7*k^4 := by
    unfold chargeSize
    rw [show k^4=k*k*k*k by simp [Nat.pow_succ],show 2^7=2*(8*8) by decide]
    ac_rfl
  rw [he]
  calc
    _ ≤ 2^7*(2^(L.log2+1))^4 :=
      Nat.mul_lt_mul_of_pos_left hk' (by decide)
    _ = 2^(7+(L.log2+1)*4) := by rw [Nat.pow_add 2 7 _,Nat.pow_mul]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      rw [show (L.log2+3).log2+3=(L.log2+3).log2+1+2 by omega,Nat.pow_add 2 _ 2]
      omega

theorem charge_scale (L : Nat) : chargeThreshold (depthAt L) ≤ 2^(2^L) := by
  by_cases hz : depthAt L=0
  · simp [hz,chargeThreshold,Catalogue.deadline,chargeSize]
  let k := depthAt L
  have hk : 0<k := by omega
  have hl : k≤L := by dsimp [k,depthAt];omega
  have he : (L.log2+3).log2+3+(k-1)=L := by dsimp [k,depthAt] at *; omega
  have hp : 0<2^(k-1) := Nat.pow_pos (by decide)
  calc
    _ ≤ (2*(chargeSize k*chargeSize k)+1)*Catalogue.capacity (chargeSize k) (k-1) :=
      Nat.mul_le_mul_right _ (by dsimp [k];omega)
    _ = (2*(chargeSize k*chargeSize k)+1)^(2^(k-1)) := by
      rw [Catalogue.capacity,Nat.mul_comm,← Nat.pow_succ,
        show Nat.succ (2^(k-1)-1)=2^(k-1) by omega]
    _ ≤ (2^(2^((L.log2+3).log2+3)))^(2^(k-1)) :=
      Nat.pow_le_pow_left (charge_base hk hl) _
    _ = _ := by rw [← Nat.pow_mul,← Nat.pow_add,he]

theorem charge_fits (N : Nat) : chargeThreshold (depthAt N.log2.log2) ≤ N := by
  by_cases hn : N=0
  · subst N; decide
  by_cases hm : N.log2=0
  · rw [hm]; exact Nat.zero_le _
  apply Nat.le_trans (charge_scale _)
  rw [← Nat.le_log2 hn,← Nat.le_log2 hm]; exact Nat.le_refl _

theorem fourfold_reach {s : State} {A : Int} {i N : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hd : DistinctThrough s A N) (hi : i≤N) :
    4*depthAt N.log2.log2*reach s A i ≤ N :=
  charge_reach h₀ hw hd hi (charge_fits N)

end LangtonsAnt.FinitePassage

#print axioms LangtonsAnt.FinitePassage.charge_scale
#print axioms LangtonsAnt.FinitePassage.charge_fits
#print axioms LangtonsAnt.FinitePassage.fourfold_reach
