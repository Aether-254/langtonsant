import BasinFordPair

/-!
# The opposite-color invariant at both kinds of horizontal entry

Outside the column, and on any horizontal arrival in the column,
the two colors differ. Between the two vertical-neighbor queries
the colors agree. This includes any westbound returns from the east.
-/
namespace LangtonsAnt.Basin.Ford

def Ready (s : State) (X : Int) := s.pos.1≠X ∨ s.dir.horizontal=true

variable {s : State} {X y z : Int}

theorem ready_free (s : State) (X : Int) (hx : s.pos.1≠X) : Ready (step s) X := by
  unfold Ready
  simp only [step]
  cases turn (s.board s.pos) s.dir <;> simp [move,Direction.horizontal,hx]

theorem ready_enter (s : State) (X : Int) (hx : s.pos.1=X) :
    Ready (step s) X ↔ ¬Ready s X := by
  cases hd : s.dir <;> cases hb : s.board s.pos <;>
    simp [Ready,step,hd,hb,hx,turn,move,Direction.horizontal,Direction.left,Direction.right]

theorem stays (s : State) (X y z : Int) (hx : s.pos.1≠X) :
    Opposite (step s) X y z ↔ Opposite s X y z := by
  have ht (k : Int) : (X,k)≠s.pos := by
    intro h
    exact hx (congrArg Prod.fst h.symm)
  simp only [Opposite,step,flip_other _ (ht _)]

theorem toggles (s : State) (X y z : Int) (hne : y≠z) (hx : s.pos.1=X)
    (hy : s.pos.2=y ∨ s.pos.2=z) :
    Opposite (step s) X y z ↔ ¬Opposite s X y z := by
  rcases hy with hy|hy
  · have he : s.pos=(X,y) := Prod.ext hx hy
    cases ha : s.board (X,y) <;> cases hb : s.board (X,z) <;>
      simp [Opposite,step,flip,he,Ne.symm hne,ha,hb]
  · have he : s.pos=(X,z) := Prod.ext hx hy
    cases ha : s.board (X,y) <;> cases hb : s.board (X,z) <;>
      simp [Opposite,step,flip,he,hne,ha,hb]

theorem Strip.invariant (h : Strip s X y z) (hw : s.pos.1<X) (ho : Opposite s X y z)
    (t : Nat) : Opposite (run s t) X y z ↔ Ready (run s t) X := by
  induction t with
  | zero => exact iff_of_true ho (Or.inl (Int.ne_of_lt hw))
  | succ t ih =>
    rw [run_succ]
    by_cases hx : (run s t).pos.1=X
    · rw [ready_enter _ _ hx,toggles _ _ _ _ h.ne hx (h.hit _ hx),ih]
    · exact iff_of_true ((stays _ _ _ _ hx).mpr (ih.mpr (Or.inl hx))) (ready_free _ _ hx)

end LangtonsAnt.Basin.Ford
