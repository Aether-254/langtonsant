import RippleHuntVerified
import RippleOptimal

/-!
# Universal ambiguity and the exact decision-length function

At each new cell, either budget may be spent. There is always enough
combined fuel to support at least A+B queries. Familiar cells cost
nothing. The lower bound below does not require a planted highway.
-/
namespace LangtonsAnt.Ripple.Hunt
open RangePower.Root.Cone.Bands (horizon)

theorem free (n : Nat) (p : Point) (d : Direction) (L : Memory)
    (A B : Nat) (h : n≤A+B) : hunt n p d L A B=true := by
  induction n generalizing p d L A B with
  | zero => rfl
  | succ n ih =>
    cases e : peek p L with
    | some c =>
      simp only [hunt,e]
      exact ih _ _ _ A B (by omega)
    | none =>
      simp only [hunt,e,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      by_cases he : 0<A
      · exact .inl ⟨he,ih _ _ _ (A-1) B (by omega)⟩
      · exact .inr ⟨by omega,ih _ _ _ A (B-1) (by omega)⟩

theorem next {A B n : Nat} : seek A B n=true ↔ n<limit A B := by
  have hh := limit_iff (A:=A) (B:=B) (n:=n)
  cases e : seek A B n <;> simp [e] at hh ⊢ <;> exact hh

theorem range (A B : Nat) :
    A+B+1≤limit A B ∧ limit A B≤horizon (A+B)+1 := by
  have hl := (next (A:=A) (B:=B)).mp (free (A+B) _ _ _ A B (Nat.le_refl _))
  refine ⟨hl,?_⟩
  apply limit_iff.mp
  cases e : seek A B (horizon (A+B)+1) with
  | false => rfl
  | true =>
    obtain ⟨a,b,ha,hb,hp,hk⟩ := seek_boards.mp e
    have := (mixed_budget ha hb hp hk).1
    omega

theorem bounds (m : Nat) : 2*m+3≤deadline m ∧ deadline m≤horizon (2*m)+3 := by
  have h := range m m
  rw [←Nat.two_mul] at h
  unfold deadline
  omega

theorem table_eq {m : Nat} (h : m≤5) : deadline m=table m := by
  apply Nat.le_antisymm
  · exact earliest.mp ((through_five h _).mpr (Nat.le_refl _))
  · exact (through_five h _).mp (earliest.mpr (Nat.le_refl _))

theorem strict_gap (A B n : Nat) :
    (∃ a b : State, Light a A ∧ Light b B ∧
      Same (signal a) (signal b) (n+2) ∧ key a≠key b) ↔ n<limit A B :=
  seek_boards.symm.trans next

end LangtonsAnt.Ripple.Hunt
