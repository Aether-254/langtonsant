import FitEscape

/-!
# Periodic targets and varying-observer finite-prefix limits
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit

/-- The period q is supplied, not necessarily the least one. -/
def Cycle (w : Nat → Bool) (q : Nat) := ∀ i, w (i+q)=w i

/-- A mark in at least one relative time residue. -/
def Nonempty (w : Nat → Bool) : Prop := ∃ i, w i=true

/-- The requested target aligns with the observed word on this prefix. -/
def Reads (s : State) (p : Box) (T : Nat) (w : Nat → Bool) (n : Nat) : Prop :=
  ∀ i<n, bit s p (T+i)=w i

/-- Neither the absolute start nor the initial thresholds need work for
two different lengths. No legitimacy or bounded padding is required. -/
def Limit (s : State) (w : Nat → Bool) : Prop :=
  ∀ n, ∃ T p, Reads s p T w n

/-- Existence, with arbitrarily late starts, of witnesses enlarging z. -/
def Beyond (s : State) (z : Box) (w : Nat → Bool) : Prop :=
  ∀ A n, ∃ T≥A, ∃ p, Covers p z ∧ Reads s p T w n

/-- Existence of arbitrarily late witnesses with legitimate thresholds. -/
def Legal (s : State) (w : Nat → Bool) : Prop :=
  ∀ A n, ∃ T≥A, ∃ p, Legit s p ∧ Reads s p T w n

/-- Automatically included in every observer's clamped box. -/
def anchor (s : State) := Grid.point s.pos

variable {s : State} {p z : Box} {w : Nat → Bool} {q n T : Nat}

theorem Cycle.mul (h : Cycle w q) (i k : Nat) : w (i+q*k)=w i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,h,ih]

theorem Cycle.lift (h : Cycle w q) (i k : Nat) : w (q*k+i)=w i := by
  rw [Nat.add_comm,h.mul]

theorem Reads.clamp (h : Reads s p T w n) :
    Covers (fronts s p 0) (anchor s) ∧ Reads s (fronts s p 0) T w n :=
  ⟨Grid.has_head s p 0,fun i hi => (Fit.head_clamp s p _).trans (h i hi)⟩

theorem Beyond.limit (h : Beyond s z w) : Limit s w := by
  intro n
  obtain ⟨T,_,p,_,he⟩ := h 0 n
  exact ⟨T,p,he⟩

theorem Beyond.legal (h : Beyond s z w) (hz : Legit s z) : Legal s w := by
  intro A n
  obtain ⟨T,ht,p,hp,he⟩ := h A n
  exact ⟨T,ht,p,hp.legit hz,he⟩

theorem Legal.limit (h : Legal s w) : Limit s w := by
  intro n
  obtain ⟨T,_,p,_,he⟩ := h 0 n
  exact ⟨T,p,he⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cycle.mul
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cycle.lift
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reads.clamp
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Beyond.limit
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Beyond.legal
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Legal.limit
