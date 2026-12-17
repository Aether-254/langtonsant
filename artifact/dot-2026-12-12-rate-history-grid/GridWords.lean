import GridIsometry

/-!
# Unique canonical observer for each visible word
-/
namespace LangtonsAnt.FinitePassage.Span.History.Grid

variable {s : State} {p q z : Box} {T n : Nat}

theorem Panel.isometric (hp : Panel s z T n p) (hq : Panel s z T n q) :
    hamming (readout s p T n) (readout s q T n)=gap p q := by
  rw [isometry s hp.covers hq.covers,hp.canonical,hq.canonical]

theorem Panel.injective (hp : Panel s z T n p) (hq : Panel s z T n q)
    (h : readout s p T n=readout s q T n) : p=q := by
  have he := (congruent s hp.covers hq.covers T n).mp h
  rwa [hp.canonical,hq.canonical] at he

theorem representative (s : State) (hp : Covers p z) (T n : Nat) :
    readout s (effective s z T n p) T n=readout s p T n := by
  have hc := effective_panel s z T n p
  exact (congruent s hc.covers hp T n).mpr hc.canonical

theorem unique (s : State) (hp : Covers p z) (T n : Nat) :
    ∃ q, Panel s z T n q ∧ readout s q T n=readout s p T n ∧
      ∀ r, Panel s z T n r → readout s r T n=readout s p T n → r=q := by
  have hc := effective_panel s z T n p
  have he := representative s hp T n
  exact ⟨_,hc,he,fun _ hr h => hr.injective hc (h.trans he.symm)⟩

end LangtonsAnt.FinitePassage.Span.History.Grid

#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.Panel.isometric
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.Panel.injective
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.representative
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.unique
