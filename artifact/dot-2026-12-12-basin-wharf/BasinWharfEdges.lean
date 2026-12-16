import BasinWharfForms

/-!
# Four distinct horizontal edges

Consecutive pose pairs witness each edge. Orientation is retained
in the alternative: at least two eastern launch heights, or the first
launch height Y and three distinct western exits at Y−1, Y+1, Y+3.
-/
namespace LangtonsAnt.Basin.Wharf

def Four (s : State) (N : Nat) (X : Int) :=
  ∃ a b c d, a<b ∧ b<c ∧ c<d ∧ Edge s N X a ∧ Edge s N X b ∧
    Edge s N X c ∧ Edge s N X d

def Reach (s : State) (N : Nat) (X D : Int) :=
  ∃ lo hi, Edge s N X lo ∧ Edge s N X hi ∧ lo+D≤hi

variable {s : State} {N : Nat} {X Y : Int} {d : Bool}

theorem Cross.edge (h : Cross s N X Y d) : Edge s N X Y := ⟨_,h⟩

theorem Edge.occupied (h : Edge s N X Y) : Hit s N (X-1) Y ∧ Hit s N X Y := by
  obtain ⟨_,h⟩ := h
  exact h.occupied

theorem Form.four (h : Form s N X Y) : Four s N X := by
  obtain ⟨h₀,h₁,h⟩ := h
  rcases h with ⟨z,hz,h₂,h₃⟩ | ⟨h₂,⟨z,hz,h₃⟩|h₃⟩
  · rcases hz with hz|hz
    · exact ⟨_,_,_,_,by omega,by omega,by omega,h₃.edge,h₂.edge,h₁.edge,h₀.edge⟩
    exact ⟨_,_,_,_,by omega,by omega,by omega,h₁.edge,h₀.edge,h₃.edge,h₂.edge⟩
  · rcases hz with hz|hz
    · exact ⟨_,_,_,_,by omega,by omega,by omega,h₃.edge,h₁.edge,h₀.edge,h₂.edge⟩
    exact ⟨_,_,_,_,by omega,by omega,by omega,h₁.edge,h₀.edge,h₂.edge,h₃.edge⟩
  exact ⟨_,_,_,_,by omega,by omega,by omega,h₁.edge,h₀.edge,h₂.edge,h₃.edge⟩

theorem Form.eastern (h : Form s N X Y) :
    (∃ z, Split Y z ∧ Cross s N X z true) ∨
    (Cross s N X (Y-1) false ∧ Cross s N X (Y+1) false ∧ Cross s N X (Y+3) false) := by
  obtain ⟨_,h₁,h⟩ := h
  rcases h with ⟨z,hz,h₂,_⟩ | ⟨h₂,h₃|h₃⟩
  · exact .inl ⟨z,hz,h₂⟩
  · exact .inl h₃
  exact .inr ⟨h₁,h₂,h₃⟩

theorem Form.one_east (h : Form s N X Y)
    (hu : ∀ y, Cross s N X y true → y=Y) : Reach s N X 4 := by
  rcases h.eastern with ⟨z,hz,h₂⟩ | ⟨h₁,_,h₃⟩
  · have := hu _ h₂
    unfold Split at hz
    omega
  exact ⟨_,_,h₁.edge,h₃.edge,by omega⟩

theorem Four.reach (h : Four s N X) : Reach s N X 3 := by
  obtain ⟨a,b,c,d,h₁,h₂,h₃,h₄,_,_,h₅⟩ := h
  exact ⟨a,d,h₄,h₅,by omega⟩

theorem four (hs : s.pos.1<X) (he : X+3≤(run s N).pos.1) (hc : Clear s N X) :
    Four s N X := by
  obtain ⟨_,_,_,hf⟩ := launch hs he hc
  exact hf.four

theorem first_four (hs : s.pos.1<X) (he : Spray.First s (X+3) N)
    (hc : ∀ i, i<N → X≤(run s i).pos.1 → (run s i).pos.1<X+3 →
      s.board (run s i).pos=false) : Four s N X := by
  apply four hs (Int.le_of_eq he.1.symm)
  rintro x y hx hy ⟨i,hi,hp⟩
  rw [←hp]
  exact hc i hi (by rwa [hp]) (he.2 i hi)

end LangtonsAnt.Basin.Wharf
