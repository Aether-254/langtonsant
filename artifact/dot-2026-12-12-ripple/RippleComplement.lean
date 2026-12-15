import RippleMirror

/-!
# Why two finite-support hypotheses matter

Reflection about x = -1/2 leaves the painted bit unchanged. Combined
with a global color swap it produces identical signals and opposite
reads at every time. A finite initial board and its reflected color
complement therefore already witness the failure without the second
finite-support hypothesis.
-/
namespace LangtonsAnt.Ripple

def reflect (p : Point) : Point := (-1-p.1,p.2)

theorem invol (p : Point) : reflect (reflect p)=p := by
  apply Prod.ext <;> simp [reflect] <;> omega

theorem reflect_mark (p : Point) : mark (reflect p)=mark p := by
  unfold mark
  simp only [decide_eq_decide]
  unfold reflect
  omega

def negative (s : State) : State :=
  ⟨fun p => !(s.board (reflect p)),reflect s.pos,swap s.dir⟩

private theorem reflect_move (p : Point) (d : Direction) :
    move (reflect p) (swap d)=reflect (move p d) := by
  cases d <;> simp [reflect,swap,move] <;> omega

private theorem reflect_flip (s : State) :
    flip (fun p => !(s.board (reflect p))) (reflect s.pos) =
    fun p => !(flip s.board s.pos (reflect p)) := by
  funext p
  by_cases he : p=reflect s.pos
  · subst p;simp [invol]
  · have hh : reflect p≠s.pos := by
      intro h
      exact he ((invol p).symm.trans (congrArg reflect h))
    rw [flip_other _ he]
    simp only [flip_other _ hh]

theorem negative_step (s : State) : step (negative s)=negative (step s) := by
  have hc : s.board s.pos≠ !(s.board s.pos) := by cases s.board s.pos <;> decide
  simp only [negative,step,invol,swap_turn _ hc,reflect_flip,reflect_move]

theorem negative_run (s : State) (n : Nat) : run (negative s) n=negative (run s n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ,ih,negative_step,run_succ]

theorem negative_signal (s : State) (n : Nat) : signal (negative s) n=signal s n := by
  rw [signal,negative_run]
  exact reflect_mark _

theorem negative_read (s : State) (n : Nat) : readColor (negative s) n= !(readColor s n) := by
  rw [readColor,negative_run]
  simp only [negative,invol,readColor]

theorem negative_key (s : State) : key (negative s)= !(key s) := by
  have ha := decode (negative s) 0
  rw [negative_signal,negative_signal,negative_read,decode] at ha
  cases h : readColor s (0+1) <;> cases hx : key s <;> cases hy : key (negative s) <;>
    simp [h,hx,hy] at ha ⊢

theorem not_both (s : State) (h : FiniteSupport s.board) :
    ¬FiniteSupport (negative s).board := by
  intro hf
  obtain ⟨i,hi⟩ := common_read h hf
  rw [negative_read] at hi
  simp at hi

end LangtonsAnt.Ripple
