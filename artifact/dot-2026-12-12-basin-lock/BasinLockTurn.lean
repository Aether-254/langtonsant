import BasinLockSlab

/-!
# The upper fence in original, not rotated, columns

The quarter-turn changes a column x at rank h to x−h.
Subtract H from the wall endpoints so that observed upper
contacts retain their original [A,B) test. Supporting columns
on lower ranks have the offsets below.
-/
namespace LangtonsAnt.Basin.Lock
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Dam

variable {s : State} {q : Bool} {A B C r : Int} {m : Nat} {P : Int → Prop}

variable {H L : Int}

abbrev rollState (s : State) (q : Bool) := rotateState (Grid.roll q) s

def roof (s : State) (q : Bool) (A B H : Int) (i : Nat) :=
  (A≤(run s i).pos.1+(H-rank s q i) ∧ (run s i).pos.1+(H-rank s q i)≤B ∧
    H-2≤rank s q i ∧ rank s q i≤H) ∨
  (A-2≤(run s i).pos.1 ∧ (run s i).pos.1≤B-2 ∧ rank s q i=H-3)

theorem shifted (s : State) (q : Bool) (i : Nat) :
    (run (rollState s q) i).pos.1=(run s i).pos.1-rank s q i := by
  unfold rollState rank height
  rw [rotate_run]
  simp only [rotateState,(Gulf.turned _ q).1]
  omega

theorem turnWall (s : State) (q : Bool) (A B H : Int) :
    wall (rollState s q) (!q) (A-H) (B-H) (-H)=wall s q A B H := by
  funext i
  apply propext
  unfold wall
  rw [shifted,rank_turned]
  omega

theorem turnFence (s : State) (q : Bool) (A B H : Int) :
    Fence (rollState s q) (!q) (A-H) (B-H) (-H)=roof s q A B H := by
  funext i
  apply propext
  unfold Fence roof
  rw [shifted,rank_turned]
  omega

structure Fresh (s : State) (q : Bool) (A H : Int) : Prop where
  start : s.pos.1<A-1
  blank : Clear s (A-1)
  west : (rollState s q).pos.1<A-H-1
  virgin : Clear (rollState s q) (A-H-1)

theorem available (f : FiniteSupport s.board) (q : Bool) (H : Int) :
    ∃ X : Int, ∀ A, X≤A → Fresh s q A H := by
  obtain ⟨u,_,c⟩ := DiagonalStrip.fresh_east_cut f
  obtain ⟨v,_,d⟩ := DiagonalStrip.fresh_east_cut (finiteSupport_rotate f (Grid.roll q))
  refine ⟨max (max (u+1) (v+H+1)) (max (s.pos.1+2) ((rollState s q).pos.1+H+2)),?_⟩
  intro A h
  exact ⟨by omega,fun p hp => c p (by omega),by omega,fun p hp => d p (by omega)⟩

theorem upper (a : Fresh s q A H) (e : A≤B) (u : ∀ i, rank s q i≤H) (n : Nat) :
    Credit (debit s q A B H n) (roof s q A B H) := by
  have m : ∀ i, -H≤rank (rollState s q) (!q) i := by
    intro i
    rw [rank_turned]
    have := u i
    omega
  have h : Rim (rollState s q) (!q) (A-H) (B-H) (-H) :=
    ⟨a.west,a.virgin,by omega,fun _ _ _ => Delta.missing m (by omega)⟩
  have z := owed h n
  unfold debit amount at z
  rw [turnWall,turnFence,show B-H-(A-H)=B-A by omega] at z
  exact z

end LangtonsAnt.Basin.Lock
