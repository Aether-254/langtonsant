import LoomSeed
import LoomUnique

/-! # Sharpness of the 21-crossing cap -/
namespace LangtonsAnt.Loom

theorem strip_step (s : State) (L : Int) (n : Nat) :
    Strip L s (n+1) ↔ Within L s.pos.1 ∧ Strip L (step s) n := by
  constructor
  · exact fun h => ⟨h 0 (by omega), h.tail 1 (by omega)⟩
  · rintro ⟨h₀,h₁⟩ k hk
    cases k with
    | zero => exact h₀
    | succ k =>
      rw [show k+1=1+k by omega,run_add]
      exact h₁ k (by omega)

theorem score_spec (s : State) (L Z : Int) (n : Nat) :
    ((score L Z s n).1 = true ↔ Strip L s n) ∧
    (score L Z s n).2 = crossings Z s n := by
  induction n generalizing s with
  | zero =>
    refine ⟨?_,rfl⟩
    have he : (score L Z s 0).1 = true ↔ Within L s.pos.1 := by
      simp [score,safe,Within]
    rw [he]
    constructor
    · intro h k hk
      rw [show k=0 by omega]
      exact h
    · exact fun h => h 0 (by omega)
  | succ n ih =>
    have ha : safe L s = true ↔ Within L s.pos.1 := by simp [safe,Within]
    have hc : cutHit Z s = true ↔ Across Z s := by simp [cutHit,Across]
    simp [score,ha,hc,(ih _).1,(ih _).2,strip_step,crossings]

theorem attaining : Strip (-1) seed 161 ∧ crossings 0 seed 161 = 21 := by
  have hs := score_spec seed (-1) 0 161
  rw [seed_checked] at hs
  exact ⟨hs.1.mp rfl,hs.2.symm⟩

theorem sharp (K : Nat) :
    (∀ (s : State) (L Z : Int) (n : Nat), FiniteSupport s.board →
      Strip L s n → crossings Z s n ≤ K) ↔ 21 ≤ K := by
  constructor
  · intro h
    exact attaining.2 ▸ h seed (-1) 0 161 seed_finite attaining.1
  · exact fun h _ _ _ _ _ hw => Nat.le_trans (twenty_one hw _) h

end LangtonsAnt.Loom
