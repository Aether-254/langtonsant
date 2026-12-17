import FitLegit

/-!
# Partial constraints on the whole half-line
-/
namespace LangtonsAnt.FinitePassage.Span.History.Fit

/-- Restrict a set of requested ticks to departures 0,...,n−1. -/
def ask (f : Nat → Bool) (n : Nat) : List Nat := (List.range n).filter f

def AllAt (s : State) (p : Box) (off on : Nat → Bool) : Prop :=
  (∀ i, off i=true → bit s p i=false) ∧ ∀ j, on j=true → bit s p j=true

def Local (s : State) (z : Box) (off on : Nat → Bool) : Prop :=
  ∀ n, test s z (ask off n) (ask on n)=true

def Global (s : State) (z : Box) (off on : Nat → Bool) : Prop :=
  ∃ p, Covers p z ∧ AllAt s p off on

variable {s : State} {z p : Box} {off on : Nat → Bool} {i n : Nat}

theorem ask_mem : i ∈ ask off n ↔ i<n ∧ off i=true := by
  simp [ask]

theorem AllAt.restrict (h : AllAt s p off on) (n : Nat) :
    Meets s p (ask off n) (ask on n) :=
  ⟨fun i hi => h.1 i (ask_mem.mp hi).2,fun j hj => h.2 j (ask_mem.mp hj).2⟩

theorem Global.local (h : Global s z off on) : Local s z off on := by
  obtain ⟨p,hp,he⟩ := h
  exact fun n => exact_fit.mpr ⟨p,hp,he.restrict n⟩

theorem local_iff : Local s z off on ↔ ∀ j, on j=true →
    bit s z j=true ∧ ∀ i, off i=true → ¬Clash s z i j := by
  constructor
  · intro h j hj
    refine ⟨(criterion.mp (h (j+1)) j (ask_mem.mpr ⟨by omega,hj⟩)).1,?_⟩
    intro i hi
    exact (criterion.mp (h (i+j+1)) j (ask_mem.mpr ⟨by omega,hj⟩)).2
      i (ask_mem.mpr ⟨by omega,hi⟩)
  intro h n
  apply criterion.mpr
  intro j hj
  obtain ⟨he,hg⟩ := h j (ask_mem.mp hj).2
  exact ⟨he,fun i hi => hg i (ask_mem.mp hi).2⟩

end LangtonsAnt.FinitePassage.Span.History.Fit

#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.ask_mem
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.AllAt.restrict
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.Global.local
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.local_iff
