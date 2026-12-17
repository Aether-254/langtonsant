import GridLeast

/-!
# Exact universal legitimate-observer roster and isometry
-/
namespace LangtonsAnt.FinitePassage.Span.History.Grid

variable {s : State} {z p q : Box} {T n : Nat} {w : List Bool}

theorem Least.isometry (h : Least s z) (hp : Legit s p) (hq : Legit s q) (T n : Nat) :
    hamming (readout s p T n) (readout s q T n)=
      gap (effective s z T n p) (effective s z T n q) :=
  started_isometry s (h.dominates hp) (h.dominates hq) T n

theorem Least.roster (h : Least s z) : w ∈ Grid.roster s z T n ↔
    ∃ p, Legit s p ∧ readout s p T n=w := by
  rw [roster_mem]
  constructor
  · rintro ⟨p,hp,rfl⟩; exact ⟨p,hp.legit h.legit,rfl⟩
  rintro ⟨p,hp,rfl⟩
  exact ⟨_,h.dominates hp,same_start s p T n⟩

theorem least_finite (f : FiniteState) : Least f.toState (base f.pos f.black) := by
  intro p
  rw [covers_base]
  constructor
  · rintro ⟨hh,hb⟩
    exact ⟨hh,fun x hx => hb x (of_decide_eq_true hx)⟩
  rintro ⟨hh,hb⟩
  exact ⟨hh,fun x hx => hb x (decide_eq_true hx)⟩

/-- No existential choice of a support witness is needed on list input. -/
def catalogue (f : FiniteState) (T n : Nat) : List (List Bool) :=
  roster f.toState (base f.pos f.black) T n

theorem catalogue_mem {f : FiniteState} : w ∈ catalogue f T n ↔
    ∃ p, Legit f.toState p ∧ readout f.toState p T n=w :=
  (least_finite f).roster

theorem catalogue_exact (f : FiniteState) (T n : Nat) :
    let z := base f.pos f.black
    (catalogue f T n).Nodup ∧
    (catalogue f T n).length=volume (fronts f.toState z T) (fronts f.toState z (T+n)) :=
  ⟨roster_nodup _ _ _ _,roster_length _ _ _ _⟩

end LangtonsAnt.FinitePassage.Span.History.Grid

#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.Least.isometry
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.Least.roster
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.least_finite
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.catalogue_mem
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.catalogue_exact
