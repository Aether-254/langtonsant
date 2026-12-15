import RibbonReady

/-!
# First doorway out of a hidden corner

The corner consists of u≥W and v≥H. A horizontal exit lands at
u=W−1 with heading 0, and a vertical exit at v=H−1 with heading 3.
No stored cell is changed before this arrival.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
namespace Paint

variable {s : State} {f : Chart} {b : Batch} {i x y m u v n j k r : Nat}
  {next : Visit} {out : Finish}

private theorem first_exit (P : State → Prop) (h : P s) (ht : ¬P (run s n)) :
    ∃ j, 0<j ∧ j≤n ∧ (∀ l<j, P (run s l)) ∧ ¬P (run s j) := by
  classical
  induction n generalizing s with
  | zero => exact False.elim (ht h)
  | succ n ih =>
    by_cases he : P (step s)
    · rw [Nat.add_comm n 1,run_add] at ht
      obtain ⟨j,hj,hn,ha,hb⟩ := ih he ht
      refine ⟨1+j,by omega,by omega,?_,by rw [run_add];exact hb⟩
      intro l hl
      cases l with
      | zero => exact h
      | succ l => rw [Nat.add_comm l 1,run_add];exact ha l (by omega)
    exact ⟨1,by omega,by omega,fun l hl => by rw [show l=0 by omega];exact h,he⟩

def inside (f : Chart) (b : Batch) (s : State) : Prop :=
  (b.W:Int)≤f.u s.pos ∧ (b.H:Int)≤f.v s.pos

def Door (f : Chart) (b : Batch) (s : State) : Prop :=
  (f.u s.pos=(b.W:Int)-1 ∧ (b.H:Int)≤f.v s.pos ∧ face f s.dir=0) ∨
  ((b.W:Int)≤f.u s.pos ∧ f.v s.pos=(b.H:Int)-1 ∧ face f s.dir=3)

theorem outside_step (hf : f.perp) (hs : inside f b s) (ht : ¬ inside f b (step s)) :
    Door f b (step s) := by
  have hd := move_axes hf (step s).dir s.pos
  change ((face f (step s).dir=0 ∧ f.u (step s).pos=f.u s.pos-1 ∧ f.v (step s).pos=f.v s.pos) ∨
    (face f (step s).dir=2 ∧ f.u (step s).pos=f.u s.pos+1 ∧ f.v (step s).pos=f.v s.pos) ∨
    (face f (step s).dir=1 ∧ f.u (step s).pos=f.u s.pos ∧ f.v (step s).pos=f.v s.pos+1) ∨
    (face f (step s).dir=3 ∧ f.u (step s).pos=f.u s.pos ∧ f.v (step s).pos=f.v s.pos-1)) at hd
  unfold Door
  unfold inside at hs ht
  omega

theorem Flight.door (h : Flight s f b n) (hs : inside f b s) (hl : Lane s f b i x y) :
    ∃ j k, 0<j ∧ j+k=n ∧ Lane (run s j) f b i x y ∧ Door f b (run s j) := by
  have ht : ¬inside f b (run s n) := by
    have := h.last.2.1
    unfold inside;omega
  obtain ⟨j,hj,hn,ha,hb⟩ := first_exit (inside f b) hs ht
  refine ⟨j,n-j,hj,by omega,hl.hidden_span j ha,?_⟩
  cases j with
  | zero => omega
  | succ j =>
    rw [run_succ] at hb ⊢
    exact outside_step h.perp (ha j (by omega)) hb

theorem every_mem {g : Nat → Bool} (h : every n g=true) (hi : i<n) : g i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    by_cases he : i=n
    · subst i;exact h.1
    exact ih h.2 (by omega)

theorem byTwo_mem {g : Nat → Bool} {lo hi q : Nat} (h : byTwo lo hi g=true)
    (hl : lo≤q) (hh : q≤hi) (hp : lo%2=q%2) : g q=true := by
  change every ((hi+2-lo)/2) (fun i => g (lo+2*i))=true at h
  have ha := every_mem h (i:=(q-lo)/2) (by omega)
  rw [show lo+2*((q-lo)/2)=q by omega] at ha
  exact ha

end Paint
end LangtonsAnt.FinitePassage.Span.Ribbon
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Flight.door
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.byTwo_mem
