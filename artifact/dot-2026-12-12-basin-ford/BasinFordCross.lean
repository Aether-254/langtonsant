import BasinFordToggle

/-!
# Crossing a sparse column costs exactly two ticks

The conclusion applies to every horizontal launch, at either height
and from either side. In particular the first eastward launch cannot
return west before a later successful attempt.
-/
namespace LangtonsAnt.Basin.Ford

variable {s : State} {X y z : Int} {N t : Nat}

theorem vertical (s : State) (hd : s.dir.horizontal=true) :
    (step s).pos.1=s.pos.1 ∧ (step s).pos.2≠s.pos.2 := by
  cases h : s.dir <;> cases hc : s.board s.pos <;>
    simp [step,h,hc,Direction.horizontal,turn,Direction.left,Direction.right,move] at hd ⊢ <;> omega

theorem reflected (a b : Bool) (d : Direction) (h : a≠b) : turn b (turn a d)=d := by
  cases a <;> cases b <;> cases d <;> first | rfl | contradiction

theorem complement (s : State) (hd : s.dir.horizontal=true)
    (hc : s.board s.pos≠s.board (step s).pos) :
    (step (step s)).dir=s.dir ∧ (step (step s)).pos.1=(move s.pos s.dir).1 := by
  obtain ⟨hx,hy⟩ := vertical s hd
  have hn : (step s).pos≠s.pos := fun h => hy (congrArg Prod.snd h)
  have he : turn ((step s).board (step s).pos) (step s).dir=s.dir := by
    change turn (flip s.board s.pos (step s).pos) (turn (s.board s.pos) s.dir)=s.dir
    rw [flip_other _ hn]
    exact reflected _ _ _ hc
  refine ⟨he,?_⟩
  change (move (step s).pos (turn ((step s).board (step s).pos) (step s).dir)).1=_
  rw [he]
  cases h : s.dir <;> simp only [move,hx]

theorem Strip.crosses (h : Strip s X y z) (hw : s.pos.1<X) (ho : Opposite s X y z)
    (hx : (run s t).pos.1=X) (hd : (run s t).dir.horizontal=true) :
    (run s (t+2)).dir=(run s t).dir ∧
      (run s (t+2)).pos.1=(move (run s t).pos (run s t).dir).1 := by
  rw [run_succ,run_succ]
  apply complement _ hd
  have hp := (h.invariant hw ho t).mpr (Or.inr hd)
  obtain ⟨ha,hb⟩ := vertical _ hd
  have hc := h.hit (t+1) (ha.trans hx)
  rw [run_succ] at hc
  rcases h.hit t hx with hy|hy <;> rcases hc with hz|hz
  · exact False.elim (hb (hz.trans hy.symm))
  · rw [show (run s t).pos=(X,y) from Prod.ext hx hy,
      show (step (run s t)).pos=(X,z) from Prod.ext (ha.trans hx) hz]
    exact hp
  · rw [show (run s t).pos=(X,z) from Prod.ext hx hy,
      show (step (run s t)).pos=(X,y) from Prod.ext (ha.trans hx) hz]
    exact Ne.symm hp
  · exact False.elim (hb (hz.trans hy.symm))

theorem Sparse.crosses (h : Sparse s X) (hw : s.pos.1<X) (he : X<(run s N).pos.1)
    (hx : (run s t).pos.1=X) (hd : (run s t).dir.horizontal=true) :
    (run s (t+2)).dir=(run s t).dir ∧
      (run s (t+2)).pos.1=(move (run s t).pos (run s t).dir).1 := by
  obtain ⟨y,z,hs⟩ := h.strip hw he
  exact hs.crosses hw (hs.initial hw he) hx hd

end LangtonsAnt.Basin.Ford
