import GridBase

/-!
# Existence and uniqueness of the minimal clamped baseline
-/
namespace LangtonsAnt.FinitePassage.Span.History.Grid

/-- Characterization by the observers lying above the baseline. -/
def Least (s : State) (z : Box) : Prop :=
  ∀ p, Covers p z ↔ Covers p (point s.pos) ∧ Legit s p

variable {s : State} {z p q : Box} {xs : List Point}

theorem inkBase_least (h : ∀ x, s.board x=true → x ∈ xs) : Least s (inkBase s xs) :=
  fun _ => covers_inkBase h

theorem Least.legit (h : Least s z) : Legit s z :=
  ((h z).mp (covers_self z)).2

theorem Least.head (h : Least s z) : Covers z (point s.pos) :=
  ((h z).mp (covers_self z)).1

theorem Least.eq (h : Least s p) (g : Least s q) : p=q :=
  covers_eq ((g p).mpr ⟨h.head,h.legit⟩) ((h q).mpr ⟨g.head,g.legit⟩)

theorem Least.dominates (h : Least s z) (hp : Legit s p) : Covers (fronts s p 0) z :=
  (h _).mpr ⟨has_head s p 0,(expands s p 0).legit hp⟩

theorem finite_ink (h : Legit s z) : FiniteSupport s.board := by
  refine ⟨cart (interval z.a z.b) (interval z.c z.d),fun x hx => ?_⟩
  exact cart_mem.mpr ⟨interval_mem.mpr (h x hx).1,interval_mem.mpr (h x hx).2⟩

theorem least_iff (s : State) : (∃ z, Least s z) ↔ FiniteSupport s.board := by
  constructor
  · rintro ⟨z,h⟩; exact finite_ink h.legit
  rintro ⟨xs,h⟩
  exact ⟨_,inkBase_least h⟩

end LangtonsAnt.FinitePassage.Span.History.Grid

#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.inkBase_least
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.Least.legit
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.Least.head
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.Least.eq
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.Least.dominates
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.finite_ink
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.least_iff
