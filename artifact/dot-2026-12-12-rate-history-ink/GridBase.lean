import GridHead

/-!
# The tight finite head-and-ink enclosure
-/
namespace LangtonsAnt.FinitePassage.Span.History.Grid

/-- The exact hull of the head and a supplied list of sites. -/
def base (h : Point) : List Point → Box
  | [] => point h
  | x::xs => hull (point x) (base h xs)

/-- The head and exactly those listed sites whose initial ink is black. -/
def inkBase (s : State) (xs : List Point) := base s.pos (xs.filter s.board)

variable {s : State} {z p q : Box} {xs : List Point}

theorem covers_self (p : Box) : Covers p p := by
  dsimp only [Covers];omega

theorem covers_eq (h : Covers p q) (g : Covers q p) : p=q := by
  exact h.hulls.1.symm.trans g.hulls.2

theorem covers_hull : Covers z (hull p q) ↔ Covers z p ∧ Covers z q := by
  dsimp only [Covers,hull]
  omega

theorem covers_base (h : Point) :
    Covers z (base h xs) ↔ Covers z (point h) ∧ ∀ x ∈ xs, Covers z (point x) := by
  induction xs with
  | nil => simp [base]
  | cons x xs ih =>
    rw [base,covers_hull,ih]
    simp only [List.forall_mem_cons]
    exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c⟩,fun ⟨a,b,c⟩ => ⟨b,a,c⟩⟩

theorem covers_inkBase (h : ∀ x, s.board x=true → x ∈ xs) :
    Covers z (inkBase s xs) ↔ Covers z (point s.pos) ∧ Legit s z := by
  rw [inkBase,covers_base]
  constructor
  · rintro ⟨hh,hx⟩
    exact ⟨hh,fun x hb => hx x (List.mem_filter.mpr ⟨h x hb,hb⟩)⟩
  rintro ⟨hh,hb⟩
  exact ⟨hh,fun x hx => hb x (List.mem_filter.mp hx).2⟩

end LangtonsAnt.FinitePassage.Span.History.Grid

#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.covers_self
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.covers_eq
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.covers_hull
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.covers_base
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.covers_inkBase
