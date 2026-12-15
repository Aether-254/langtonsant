import PulseMachine

/-!
# Small checkable links for splitting the corner traversal

Each local check names at most two successors. The generator selects
where to stop and invoke kernel reduction. The links themselves are
checked too: an omission is harmless only if the gate or a color rule
already eliminates the missing successor.
-/
namespace LangtonsAnt.FinitePassage.Pulse

private theorem monotone {n j d w : Nat} {next : Nat → Nat → Nat → Bool}
    (h : fork (n+1) j d w next=true)
    (hm : ∀ a b c, next a b c=true → scan n a b c=true) :
    scan (n+1) j d w=true := by
  rw [scan]
  unfold fork at h ⊢
  dsimp only at h ⊢
  simp only [Bool.or_eq_true,Bool.and_eq_true] at h ⊢
  rcases h with h|⟨h₁,h₂⟩
  · exact .inl h
  exact .inr ⟨h₁.imp_right (hm _ _ _),h₂.imp_right (hm _ _ _)⟩

def key (a b c i j k : Nat) : Bool := (i==a && j==b && k==c)

private theorem named {n a b c i j k : Nat} (h : scan n a b c=true)
    (he : key a b c i j k=true) : scan n i j k=true := by
  simp only [key,Bool.and_eq_true,beq_iff_eq] at he
  rw [he.1.1,he.1.2,he.2];exact h

theorem single {n j d w a b c : Nat}
    (hc : scan n a b c=true) (h : fork (n+1) j d w (key a b c)=true) :
    scan (n+1) j d w=true :=
  monotone h (fun _ _ _ he => named hc he)

theorem both {n j d w a b c A B C : Nat}
    (h₁ : scan n a b c=true) (h₂ : scan n A B C=true)
    (h : fork (n+1) j d w (fun i j k => key a b c i j k || key A B C i j k)=true) :
    scan (n+1) j d w=true := by
  apply monotone h
  intro i j k he
  rcases Bool.or_eq_true_iff.mp he with ha|hb
  · exact named h₁ ha
  exact named h₂ hb

end LangtonsAnt.FinitePassage.Pulse

#print axioms LangtonsAnt.FinitePassage.Pulse.single
#print axioms LangtonsAnt.FinitePassage.Pulse.both
