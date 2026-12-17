import RepriseAtlas

/-!
# Raw threshold displacement removes varying observers from approximation
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

open Noisy Cost

/-- Vanishing total price at unit coefficients. Starts and observers
may depend on c and N, with no bound except this tested sum. -/
def Vanish (s : State) (z : Box) (w : Nat → Bool) :=
  ∀ c N, ∃ n≥N, ∃ t p, c*(gap p z+errors s p w t n)<n

/-- The observer is fixed at z, while starts may still vary. -/
def NearAt (s : State) (z : Box) (w : Nat → Bool) :=
  ∀ c N, ∃ n≥N, ∃ t, c*errors s z w t n<n

variable {s : State} {w : Nat → Bool} {z : Box}

theorem ledger (s : State) (z p : Box) (w : Nat → Bool) (t n : Nat) :
    errors s z w t n≤(defects s p z t n).length+errors s p w t n := by
  induction n with
  | zero => simp [errors,mismatch,marks]
  | succ n ih =>
    unfold errors mismatch at *
    rw [marks_step,marks_step,step_count]
    dsimp only at ih ⊢
    cases w n <;> cases bit s z (t+n) <;> cases bit s p (t+n) <;>
      simp [tick,charge] <;> omega

theorem transfer (s : State) (z p : Box) (w : Nat → Bool) (t n : Nat) :
    errors s z w t n≤gap p z+errors s p w t n :=
  Nat.le_trans (ledger s z p w t n) (Nat.add_le_add_right (bound _ _ _ _ _) _)

theorem vanish_iff : Vanish s z w ↔ NearAt s z w := by
  constructor
  · intro h c N
    obtain ⟨n,hn,t,p,he⟩ := h c N
    exact ⟨n,hn,t,Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c (transfer _ _ _ _ _ _)) he⟩
  intro h c N
  obtain ⟨n,hn,t,he⟩ := h c N
  exact ⟨n,hn,t,z,by rw [(gap_zero z z).mpr rfl,Nat.zero_add];exact he⟩

theorem Vanish.near (h : Vanish s z w) : Near s w := by
  intro c N
  obtain ⟨n,hn,t,he⟩ := vanish_iff.mp h c N
  exact ⟨n,hn,t,z,he⟩

theorem Vanish.change (h : Vanish s z w) (y : Box) : Vanish s y w := by
  intro c N
  obtain ⟨n,hn,t,he⟩ := vanish_iff.mp h (2*c) (N+2*c*gap z y+1)
  refine ⟨n,by omega,t,z,?_⟩
  rw [Nat.mul_assoc] at he
  rw [Nat.mul_add]
  rw [Nat.mul_assoc 2 c (gap z y)] at hn
  omega

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.ledger
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.transfer
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.vanish_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Vanish.near
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Vanish.change
