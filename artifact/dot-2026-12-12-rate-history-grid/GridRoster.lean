import GridCells

/-!
# Exact list of untagged record windows across all enclosing observers
-/
namespace LangtonsAnt.FinitePassage.Span.History.Grid

/-- Keep exactly the words at the vertices of the clipped integer grid.
The base z is fixed; p may independently enlarge all four thresholds. -/
def roster (s : State) (z : Box) (T n : Nat) : List (List Bool) :=
  (boxes (fronts s z T) (fronts s z (T+n))).map (fun p => readout s p T n)

variable {s : State} {z : Box} {T n : Nat} {w : List Bool}

theorem roster_panel : w ∈ roster s z T n ↔
    ∃ p, Panel s z T n p ∧ readout s p T n=w := by
  simp only [roster,List.mem_map,boxes_mem,Panel]

theorem roster_mem : w ∈ roster s z T n ↔
    ∃ p, Covers p z ∧ readout s p T n=w := by
  rw [roster_panel]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp.covers,rfl⟩
  rintro ⟨p,hp,rfl⟩
  exact ⟨_,effective_panel s z T n p,representative s hp T n⟩

theorem roster_nodup (s : State) (z : Box) (T n : Nat) :
    (roster s z T n).Nodup := by
  apply image _ (boxes_nodup _ _)
  intro p hp q hq he
  have h : Panel s z T n p := boxes_mem.mp hp
  exact h.injective (boxes_mem.mp hq) he

theorem roster_length (s : State) (z : Box) (T n : Nat) :
    (roster s z T n).length=volume (fronts s z T) (fronts s z (T+n)) := by
  rw [roster,List.length_map]
  exact boxes_length (growing s z (Nat.le_add_right T n))

end LangtonsAnt.FinitePassage.Span.History.Grid

#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.roster_panel
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.roster_mem
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.roster_nodup
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.roster_length
