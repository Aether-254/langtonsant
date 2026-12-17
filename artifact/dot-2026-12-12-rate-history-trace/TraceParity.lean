import TraceTail
import RecordAxes

/-!
# Visibility is the parity of the relative departure offset
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit

open Fit

/-- The parity is taken in the target word, relative to its start, not
at an absolute clock tick on the observed run. -/
def Visible (w : Nat → Bool) (i : Nat) : Prop :=
  ∃ j, w j=true ∧ j%2=i%2

def Mixed (w : Nat → Bool) : Prop := ∀ i, Visible w i

/-- Projection keeps just the target's active relative time parities.
The initial thresholds z are fixed. -/
def Projection (s : State) (z : Box) (T : Nat) (w : Nat → Bool) : Prop :=
  ∀ i, w i=true ↔ bit s z (T+i)=true ∧ Visible w i

def LateProjection (s : State) (z : Box) (w : Nat → Bool) : Prop :=
  ∀ A, ∃ T≥A, Projection s z T w

variable {s : State} {z : Box} {w : Nat → Bool} {q i j : Nat}

theorem axis (s : State) (T i j : Nat) :
    (side s (T+i)).horizontal=(side s (T+j)).horizontal ↔ i%2=j%2 := by
  change arrivalX s (T+i)=arrivalX s (T+j) ↔ _
  rw [arrival_shift,arrival_shift s T j]
  by_cases hi : i%2=0 <;> by_cases hj : j%2=0 <;>
    simp only [hi,hj,ite_true,ite_false] <;> cases arrivalX s T <;> simp <;> omega

theorem Visible.early (h : Visible w i) (hw : Cycle w q) (hq : 0<q) :
    ∃ j<2*q, w j=true ∧ j%2=i%2 := by
  obtain ⟨j,hj,he⟩ := h
  refine ⟨j%(2*q),Nat.mod_lt _ (by omega),?_,?_⟩
  · have h₂ : Cycle w (2*q) := fun i => by rw [Nat.two_mul,←Nat.add_assoc,hw,hw]
    rw [←h₂.mul _ (j/(2*q)),Nat.mod_add_div,hj]
  exact (Nat.mod_mod_of_dvd j ⟨q,rfl⟩).trans he

theorem mixed_of_pair (hi : w i=true) (hj : w j=true) (he : i%2≠j%2) :
    Mixed w := by
  intro n
  by_cases h : i%2=n%2
  · exact ⟨i,hi,h⟩
  exact ⟨j,hj,by omega⟩

theorem Cycle.odd (hw : Cycle w q) (ho : q%2≠0) (h : Nonempty w) : Mixed w := by
  obtain ⟨i,hi⟩ := h
  exact mixed_of_pair hi ((hw i).trans hi) (by omega)

end LangtonsAnt.FinitePassage.Span.History.TraceLimit

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.axis
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Visible.early
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.mixed_of_pair
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cycle.odd
