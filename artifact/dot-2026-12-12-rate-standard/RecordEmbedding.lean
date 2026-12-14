import RecordStencil

/-!
# Embedding a relative stencil into an actual run

The traced box need only be contained in the arbitrary historical box.
Consequently every actual record is a stencil mark, even at the start
of a standard word when old history may suppress some marks.
-/
namespace LangtonsAnt.FinitePassage.Span.Stencil

structure Fits (s : State) (a b c d : Int) (t : Nat) (o : Point) (w : Trace) : Prop where
  pos : (run s t).pos=addPoint o w.pos
  dir : (run s t).dir=w.dir
  loX : westEnd s a t≤o.1+w.lo.1
  hiX : o.1+w.hi.1≤eastEnd s b t
  loY : westEnd (rotateState .east s) c t≤o.2+w.lo.2
  hiY : o.2+w.hi.2≤eastEnd (rotateState .east s) d t

variable {s : State} {a b c d : Int} {t : Nat} {o : Point} {w : Trace} {r : Bool}

theorem initial (s : State) (a b c d : Int) (t : Nat) :
    Fits s a b c d t (run s t).pos (origin (run s t).dir) := by
  have hx := head s a b t
  have hy := head (rotateState .east s) c d t
  rw [rotate_run] at hy
  change _ ≤ (run s t).pos.2 ∧ (run s t).pos.2 ≤ _ at hy
  refine ⟨by simp [origin,addPoint],rfl,?_,?_,?_,?_⟩
  · simpa [origin] using hx.1
  · simpa [origin] using hx.2
  · simpa [origin] using hy.1
  · simpa [origin] using hy.2

private theorem rotated_x (s : State) (t : Nat) :
    (run (rotateState .east s) t).pos.1=(run s t).pos.2 := by
  rw [rotate_run];rfl

private theorem west_step (s : State) (a : Int) (t : Nat) :
    westEnd s a (t+1)=min (westEnd s a t) (run s (t+1)).pos.1 := by
  unfold westEnd;rw [edge];omega

private theorem east_step (s : State) (b : Int) (t : Nat) :
    eastEnd s b (t+1)=max (eastEnd s b t) (run s (t+1)).pos.1 := by
  unfold eastEnd;rw [edge]

theorem Fits.move_pos (h : Fits s a b c d t o w) (hr : readColor s t=r) :
    (run s (t+1)).pos=addPoint o (move w.pos (turn r w.dir)) := by
  change move (run s t).pos (turn (readColor s t) (run s t).dir)=_
  rw [hr,h.pos,h.dir,move_addPoint]

theorem Fits.next (h : Fits s a b c d t o w) (hr : readColor s t=r) (i : Nat) :
    Fits s a b c d (t+1) o (advance w i r) := by
  have hm := h.move_pos hr
  have hl := h.loX
  have hh := h.hiX
  have hly := h.loY
  have hhy := h.hiY
  refine ⟨hm,?_,?_,?_,?_,?_⟩
  · change turn (readColor s t) (run s t).dir=turn r w.dir
    rw [hr,h.dir]
  · rw [west_step,hm]
    simp only [advance,addPoint];omega
  · rw [east_step,hm]
    simp only [advance,addPoint];omega
  · rw [west_step,rotated_x,hm]
    simp only [advance,addPoint]
    omega
  · rw [east_step,rotated_x,hm]
    simp only [advance,addPoint]
    omega

theorem Fits.passes (h : Fits s a b c d t o w) (hr : readColor s t=r)
    (he : record s a b c d t=true) : beyond w (move w.pos (turn r w.dir))=true := by
  have hl := h.loX
  have hh := h.hiX
  have hly := h.loY
  have hhy := h.hiY
  rw [record,newColumn,newColumn,Bool.or_eq_true,decide_eq_true_eq,
    decide_eq_true_eq,rotated_x,h.move_pos hr] at he
  rw [beyond,decide_eq_true_eq]
  simp only [addPoint] at he
  omega

theorem tracking (s : State) (a b c d : Int) (T : Nat)
    (hc : ∀ i, readColor s (T+i)=certifiedColor i) (n : Nat) :
    Fits s a b c d (T+n) (run s T).pos (trace (run s T).dir n) ∧
    ∀ j<n, record s a b c d (T+j)=true → j∈(trace (run s T).dir n).marks := by
  induction n with
  | zero => exact ⟨initial s a b c d T,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    have hr := (hc n).trans (bits n)
    rw [trace,←Nat.add_assoc T n 1]
    refine ⟨ih.1.next hr n,?_⟩
    intro j hj he
    by_cases hn : j=n
    · subst j
      simp only [advance,ih.1.passes hr he,ite_true,List.mem_cons_self]
    have hm := ih.2 j (by omega) he
    simp only [advance]
    split
    · exact List.mem_cons_of_mem _ hm
    exact hm

end LangtonsAnt.FinitePassage.Span.Stencil

#print axioms LangtonsAnt.FinitePassage.Span.Stencil.Fits.next
#print axioms LangtonsAnt.FinitePassage.Span.Stencil.Fits.passes
#print axioms LangtonsAnt.FinitePassage.Span.Stencil.tracking
