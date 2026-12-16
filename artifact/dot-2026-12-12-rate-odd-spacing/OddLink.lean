import OddMachine
import PulseLink

/-!
# Sound certificates can be split at arbitrary binary branch cuts.
-/
namespace LangtonsAnt.FinitePassage.Pulse.Odd

variable {q : Nat}

private theorem monotone {n j d w : Nat} {next : Nat → Nat → Nat → Bool}
    (h : fork q (n+1) j d w next=true)
    (hm : ∀ a b c, next a b c=true → scan q n a b c=true) :
    scan q (n+1) j d w=true := by
  rw [scan]
  unfold fork at h ⊢
  dsimp only at h ⊢
  simp only [Bool.or_eq_true,Bool.and_eq_true] at h ⊢
  rcases h with h|⟨h₁,h₂⟩
  · exact .inl h
  exact .inr ⟨h₁.imp_right (hm _ _ _),h₂.imp_right (hm _ _ _)⟩

private theorem named {n a b c i j k : Nat} (h : scan q n a b c=true)
    (he : key a b c i j k=true) : scan q n i j k=true := by
  simp only [key,Bool.and_eq_true,beq_iff_eq] at he
  rw [he.1.1,he.1.2,he.2];exact h

theorem single {n j d w a b c : Nat}
    (hc : scan q n a b c=true) (h : fork q (n+1) j d w (key a b c)=true) :
    scan q (n+1) j d w=true :=
  monotone h (fun _ _ _ he => named hc he)

theorem both {n j d w a b c A B C : Nat}
    (h₁ : scan q n a b c=true) (h₂ : scan q n A B C=true)
    (h : fork q (n+1) j d w (fun i j k => key a b c i j k || key A B C i j k)=true) :
    scan q (n+1) j d w=true := by
  apply monotone h
  intro i j k he
  rcases Bool.or_eq_true_iff.mp he with ha|hb
  · exact named h₁ ha
  exact named h₂ hb

end LangtonsAnt.FinitePassage.Pulse.Odd

#print axioms LangtonsAnt.FinitePassage.Pulse.Odd.single
#print axioms LangtonsAnt.FinitePassage.Pulse.Odd.both
