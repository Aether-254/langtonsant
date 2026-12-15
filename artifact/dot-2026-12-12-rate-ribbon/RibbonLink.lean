import EntryThirtyOne

/-!
# A pair of records on an arbitrary compass axis

Arrival times, not departure ticks, are used below. The leading
half-plane is clear even at *earlier* times. In particular the record
on an independent second axis bounds the initial corner as well.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
open Entry

def along (d : Direction) (p : Point) : Int :=
  match d with
  | .east => p.1
  | .west => -p.1
  | .north => p.2
  | .south => -p.2

theorem along_rotate (r d : Direction) (p : Point) :
    along (rotateDir r d) (rotatePoint r p)=along d p := by
  cases r <;> cases d <;>
    simp [along,rotateDir,rotatePoint,Direction.right,Direction.left]

structure Link (s : State) (j n : Nat) : Prop where
  past : ∀ i<j, along (run s j).dir (run s i).pos < along (run s j).dir (run s j).pos
  clear : ∀ i≤j, ∀ p : Point, along (run s j).dir (run s j).pos ≤ along (run s j).dir p →
    (run s i).board p=false
  bound : ∀ i<n, along (run s j).dir (run s (j+i)).pos ≤ along (run s j).dir (run s j).pos
  next : along (run s j).dir (run s (j+n)).pos=along (run s j).dir (run s j).pos+1
  facing : (run s (j+n)).dir=(run s j).dir

variable {s : State} {a b : Int} {j n t : Nat}

theorem Link.unrotate {r : Direction} (h : Link (rotateState r s) j n) : Link s j n := by
  have hc (i : Nat) (hi : i≤j) (p : Point) := h.clear i hi (rotatePoint r p)
  obtain ⟨ha,_,hb,hn,hd⟩ := h
  simp only [rotate_run] at ha hc hb hn hd
  simp only [rotateState,along_rotate,rotatePoint_inverse] at ha hc hb hn hd
  refine ⟨ha,hc,hb,hn,?_⟩
  have hh (d : Direction) : rotateDir (inverseRotation r) (rotateDir r d)=d := by
    cases d <;> cases r <;> rfl
  exact (hh _).symm.trans ((congrArg (rotateDir (inverseRotation r)) hd).trans (hh _))

theorem east_link (h : Pair s a b t n) (hs : Supported s a b)
    (he : eastEnd s b t<(run s (t+1)).pos.1) : Link s (t+1) n := by
  have hd := (advance_east he).2
  have ha (i : Nat) (hi : i≤t) : eastEnd s b i≤eastEnd s b t :=
    (edges_mono s a b hi).2
  constructor
  · intro i hi
    rw [hd]
    have := (head s a b i).2
    exact Int.lt_of_le_of_lt (Int.le_trans this (ha _ (by omega))) he
  · intro i hi p hp
    rw [hd] at hp
    change (run s (t+1)).pos.1≤p.1 at hp
    have hu (r : Nat) (hr : r≤t) : (run s r).board p=false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      have := Int.le_trans (support hs r p hh).2 (ha r hr)
      omega
    by_cases hl : i≤t
    · exact hu i hl
    rw [show i=t+1 by omega,run_succ]
    have hx := (head s a b t).2
    change flip (run s t).board (run s t).pos p=false
    rw [flip_other _ (show p≠(run s t).pos by intro heq;rw [heq] at hp;omega)]
    exact hu t (by omega)
  · intro i hi
    rw [hd]
    have hh := (head s a b (t+1+i)).2
    rw [h.ceiling he i hi] at hh
    exact hh
  · rw [hd];exact h.landing he
  have hn := h.positive
  have hx := h.ceiling he (n-1) (by omega)
  rw [show t+1+(n-1)=t+n by omega] at hx
  have hl := h.landing he
  rw [show t+1+n=t+n+1 by omega] at hl ⊢
  rw [(advance_east (s:=s) (b:=b) (t:=t+n) (by omega)).2]
  exact hd.symm

theorem link (h : Pair s a b t n) (hs : Supported s a b) : Link s (t+1) n := by
  have hl := h.left
  rw [newColumn,decide_eq_true_eq] at hl
  rcases hl with hw|he
  · apply Link.unrotate (r:=.south)
    apply east_link h.opposite hs.opposite
    rw [(turn_end s a b t).1,rotate_run]
    change _< -(run s (t+1)).pos.1
    omega
  exact east_link h hs he

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Link.unrotate
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.link
