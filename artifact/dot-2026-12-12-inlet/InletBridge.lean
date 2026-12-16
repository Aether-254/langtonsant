import InletPath
import BightTrigger

/-!
# Position-only criterion on the original path

A record witness compares finitely many head positions, without
inspecting directions or colors. The radius is only used to ensure
a fresh layer margin; it is unnecessary in the cofinal predicate.
-/
namespace LangtonsAnt.Pigment.Inlet
open Palette Bight
open Buoy (place place_inj)
set_option maxHeartbeats 760000
variable {s : State} {f : FiniteState} {r : Direction} {o p : Point} {t k : Nat}

theorem position (r : Direction) (o : Point) (s : State) (i : Nat) :
    (run s i).pos=place r o (run (normalize r o s) i).pos := by
  have v := congrArg State.pos (pose_run r o (normalize r o s) i)
  rw [pose_normalize] at v
  exact v

theorem here (r : Direction) (o : Point) (s : State) (i : Nat) (p : Point) :
    (run s i).pos=place r o p ↔ (run (normalize r o s) i).pos=p := by
  rw [position r o s i]
  exact ⟨fun e => place_inj e,congrArg _⟩

theorem offset (r : Direction) (o : Point) (s : State) (i : Nat) :
    Bight.level r (run s i).pos=Bight.level r o+weight (run (normalize r o s) i).pos := by
  rw [position r o s i,shifted]

theorem zero (r : Direction) (o : Point) : place r o (0,0)=o := by
  cases r <;> apply Prod.ext <;> simp [place,rotatePoint,addPoint]

structure Record (s : State) (t : Nat) (r : Direction) (o : Point) : Prop where
  endAt : (run s t).pos=o
  last : ∃ j, t=j+1 ∧ (run s j).pos=place r o (-1,0)
  past : ∀ i<t, Bight.level r (run s i).pos<Bight.level r o

theorem Record.arrival (z : Record f.toState t r o) (b : 2*(radius f:Int)+2<Bight.level r o) :
    Arrival (normalize r o f.toState) t := by
  have x := (here r o f.toState t (0,0)).mp (z.endAt.trans (zero r o).symm)
  refine ⟨?_,?_,?_,x,?_⟩
  · have u := offset r o f.toState 0
    rw [run_zero,run_zero] at u
    have a := Bight.bounded r f.toState.pos
    have l : norm f.toState.pos≤radius f := norm_le (s:=f) (List.mem_cons_self ..)
    omega
  · intro p a
    have v := view_bit r o f.toState 0 p
    change (normalize r o f.toState).board p=f.toState.board (place r o p) at v
    rw [v]
    apply decide_eq_false
    intro m
    have q := norm_le (s:=f) (List.mem_cons_of_mem f.pos m)
    have y := Bight.bounded r (place r o p)
    rw [shifted] at y
    omega
  · intro i h
    have v := z.past i h
    rw [offset r o f.toState i] at v
    omega
  obtain ⟨j,rfl,m⟩ := z.last
  have a := move_into (normalize r o f.toState) j
  rw [(here ..).mp m,x] at a
  cases d : (run (normalize r o f.toState) (j+1)).dir <;> rw [d] at a <;>
    first | rfl | contradiction

theorem Record.trigger (z : Record f.toState t r o) (b : 2*(radius f:Int)+2<Bight.level r o) :
    Edge f.toState t r o ↔ ∃ i, i+4<t ∧ (run f.toState i).pos=place r o (-2,0) := by
  have a := z.arrival b
  have w := a.path
  simp only [←here] at w
  rw [normalize_run] at w
  constructor
  · exact fun e => w.mp e.receipt
  intro h
  refine ⟨?_,?_,z.past,w.mpr h⟩
  · rw [view,←normalize_run];exact a.origin
  rw [view,←normalize_run];exact a.east

theorem Edge.record (e : Edge s t r o) (h : 0<t) : Record s t r o := by
  refine ⟨e.at_edge,?_,e.past⟩
  cases t with
  | zero => omega
  | succ j =>
    refine ⟨j,rfl,(here ..).mpr ?_⟩
    have v := move_into (normalize r o s) j
    rw [normalize_run r o s (j+1)] at v
    change move _ (view r o s (j+1)).dir=(view r o s (j+1)).pos at v
    rw [e.facing,e.origin] at v
    simp only [move,Prod.mk.injEq] at v
    apply Prod.ext <;> simp only <;> omega

#print axioms position
#print axioms here
#print axioms offset
#print axioms Record.arrival
#print axioms Record.trigger
#print axioms Edge.record
end LangtonsAnt.Pigment.Inlet
