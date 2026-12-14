import LoopCriteria
import HammingMass

/-!
# Frequent returns outside any Hamming ball

If n < L·V(p) on arbitrarily long prefixes, then for each r arbitrarily
many visits to p occur at times t where r·t ≤ (rL+1)·(V(p)+1), with
V(p) counted before t. This persists after excluding any fixed ball of
boards: such balls have zero upper density on every trajectory.
-/

namespace LangtonsAnt.RangePower.Patch.Loop
open Occupation (Frequent)
open Hamming (Ball)
noncomputable section

variable {s : State} {p : Point} {L : Nat}

private theorem charge {M W r : Nat} {P : State → Prop}
    (h : ∀ t, M < visits s t p → (run s t).pos=p →
      r*t ≤ W*(visits s t p+1) → P (run s t)) (n : Nat) :
    W*visits s n p ≤ r*n + W*(M+1) + W*Hamming.count P s n := by
  induction n with
  | zero =>
    have hz : visits s 0 p = 0 := rfl
    rw [hz,Nat.mul_zero]
    exact Nat.zero_le _
  | succ n ih =>
    have hv : visits s (n+1) p = visits s n p + if (run s n).pos=p then 1 else 0 := by
      by_cases hx : (run s n).pos=p <;>
        simp only [visits,Mouth.visits_eq,Mouth.tally_end,hx,↓reduceIte]
    rw [hv,Hamming.count_step,Nat.mul_succ r]
    by_cases hp : (run s n).pos=p
    · rw [ite_eq_left hp]
      by_cases hm : M < visits s n p
      · by_cases hw : r*n ≤ W*(visits s n p+1)
        · rw [ite_eq_left (h _ hm hp hw),Nat.mul_succ W,Nat.mul_succ W (Hamming.count _ _ _)]
          omega
        · omega
      · have hu := Nat.mul_le_mul_left W (show visits s n p+1 ≤ M+1 by omega)
        omega
    · rw [ite_eq_right hp,Nat.add_zero,Nat.mul_add W (Hamming.count _ _ _)]
      omega

theorem far_return (h : Frequent (fun T _ => T=0) s p L) (r M R : Nat) (C : Board) :
    ∃ t, AtReturn s p r (r*L+1) 0 t ∧ M < visits s t p ∧ ¬Ball C R (run s t) := by
  apply Classical.byContradiction
  intro hn
  let W := r*L+1
  let D := L * (2*W)
  have he (t : Nat) (hm : M < visits s t p) (ht : (run s t).pos=p)
      (hw : r*t ≤ W*(visits s t p+1)) : Ball C R (run s t) := by
    apply Classical.byContradiction
    exact fun hb => hn ⟨t,⟨rfl,ht,hw⟩,hm,hb⟩
  obtain ⟨T,n,⟨hT,hp⟩,hv⟩ := h.unbounded (Hamming.loss R (2*D) + 2*(W*(M+1)))
  rw [hT,run_zero] at hv
  rw [hT] at hp
  change n < L * visits s n p at hp
  have h₁ := charge he n
  have hh : D * Hamming.count (Ball C R) s n ≤ n :=
    Hamming.ball_sparse R D C s 0 n (by have := visits_le_length s n p;omega)
  have h₂ : 2 * (W * Hamming.count (Ball C R) s n) < visits s n p := by
    unfold D at hh
    rw [Nat.mul_assoc,Nat.mul_assoc] at hh
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hh hp)
  have h₃ := Nat.mul_le_mul_left r (Nat.le_of_lt hp)
  rw [←Nat.mul_assoc] at h₃
  have hu : W*visits s n p = r*L*visits s n p + visits s n p := by
    unfold W
    rw [Nat.add_mul,Nat.one_mul]
  omega

end
end LangtonsAnt.RangePower.Patch.Loop
