import HistoryHull

/-!
# Moving just one wall outward before the head crosses it
-/
namespace LangtonsAnt.FinitePassage.Span.History

def Shift (p q : Box) (n : Nat) : Prop :=
  q={p with a:=p.a-n} ∨ q={p with b:=p.b+n} ∨
  q={p with c:=p.c-n} ∨ q={p with d:=p.d+n}

def fatten (p : Box) (n : Nat) : Box :=
  ⟨p.a-n,p.b+n,p.c-n,p.d+n⟩

variable {s : State} {p q z : Box} {t u n : Nat}

theorem Covers.hulls (h : Covers p q) : hull p q=p ∧ hull q p=p := by
  cases p;cases q
  dsimp only [Covers] at h
  simp only [hull,Box.mk.injEq];omega

theorem intact (h : Covers p (fronts s q t)) : fronts s p t=p := by
  rw [rewatch s (h.trans (expands s q t))]
  exact h.hulls.1

theorem caught (h : Covers p q) (g : Covers (fronts s q t) p) :
    fronts s p t=fronts s q t := by
  rw [rewatch s h]
  exact g.hulls.2

theorem Shift.covers (h : Shift p q n) : Covers q p := by
  rcases h with rfl|rfl|rfl|rfl <;> dsimp only [Covers] <;> omega

theorem Shift.cost (h : Shift p q n) : gap p q=n := by
  rcases h with rfl|rfl|rfl|rfl <;> dsimp only [gap,apart] <;> omega

theorem choose_wall (h : Covers z p) (g : ¬Covers (fatten p n) z) :
    ∃ q, Shift p q n ∧ Covers z q := by
  dsimp only [Covers,fatten] at h g
  by_cases ha : z.a≤p.a-n
  · exact ⟨_,.inl rfl,by dsimp only [Covers];omega⟩
  by_cases hb : p.b+n≤z.b
  · exact ⟨_,.inr (.inl rfl),by dsimp only [Covers];omega⟩
  by_cases hc : z.c≤p.c-n
  · exact ⟨_,.inr (.inr (.inl rfl)),by dsimp only [Covers];omega⟩
  exact ⟨_,.inr (.inr (.inr rfl)),by dsimp only [Covers];omega⟩

end LangtonsAnt.FinitePassage.Span.History

#print axioms LangtonsAnt.FinitePassage.Span.History.Covers.hulls
#print axioms LangtonsAnt.FinitePassage.Span.History.intact
#print axioms LangtonsAnt.FinitePassage.Span.History.caught
#print axioms LangtonsAnt.FinitePassage.Span.History.Shift.covers
#print axioms LangtonsAnt.FinitePassage.Span.History.Shift.cost
#print axioms LangtonsAnt.FinitePassage.Span.History.choose_wall
