import TideUniform
import ReserveFiber

/-!
# All-active presentations in a fixed pose

Normalize or undo normalization by a quarter turn and a translation.
No extra presentation choices will change the pose of the given
input. An all-active duplicate-free list has minimum tape cost,
and every minimum tape has one in the specified frame.
-/
namespace LangtonsAnt.Pigment.Quay
open Strata Ledger
set_option maxHeartbeats 770000
variable {f g : FiniteState} {x : Stream} {c n : Nat}

structure Live (f : FiniteState) : Prop where
  unique : f.black.Nodup
  read : ∃ n, Covered f n

theorem Live.move_to (h : Live g) (f : FiniteState) :
    ∃ u, Live u ∧ u.black.length=g.black.length ∧ trace u=trace g ∧
      u.pos=f.pos ∧ u.dir=f.dir := by
  obtain ⟨r,o,a,b⟩ := align g.toState f.toState
  let u := (g.rotate r).translate o
  have t : u.toState=translate o (rotateState r g.toState) := by
    rw [←FiniteState.toState_rotate,←FiniteState.toState_translate]
  refine ⟨u,⟨?_,?_⟩,?_,?_,(congrArg State.pos t).trans a,(congrArg State.dir t).trans b⟩
  · have q : (g.black.map (rotatePoint r)).Nodup := by
      apply h.unique.map
      intro p v d e
      apply d
      simpa only [rotatePoint_inverse] using congrArg (rotatePoint (inverseRotation r)) e
    apply q.map
    intro p v d e
    apply d
    simpa only [subPoint_addPoint] using congrArg (fun z => subPoint z o) e
  · obtain ⟨j,m⟩ := h.read
    refine ⟨j,fun p l => ?_⟩
    obtain ⟨y,s,rfl⟩ := List.mem_map.mp l
    obtain ⟨x,z,rfl⟩ := List.mem_map.mp s
    obtain ⟨k,v,e⟩ := m x z
    refine ⟨k,v,?_⟩
    rw [t,translate_run,rotate_run]
    exact congrArg (fun p => addPoint o (rotatePoint r p)) e
  · simp only [u,FiniteState.translate,FiniteState.rotate,List.length_map]
  funext j
  rw [trace,trace,t,translate_readColor,rotate_readColor]

theorem Live.min (h : Live f) : Minimal f.black.length (trace f) := by
  obtain ⟨u,l,e,b,p,d⟩ := h.move_to ⟨[],(0,0),.north⟩
  obtain ⟨n,w⟩ := l.read
  rw [←e,←b]
  exact visible_min ⟨p,d⟩ l.unique w

theorem realize (h : Minimal c x) (f : FiniteState) :
    ∃ g, Live g ∧ g.black.length=c ∧ trace g=x ∧ g.pos=f.pos ∧ g.dir=f.dir := by
  obtain ⟨u,_,d,w,e,b⟩ := min_present h
  obtain ⟨g,l,r,a,p,v⟩ := (show Live u from ⟨d,b⟩).move_to f
  exact ⟨g,l,r.trans w,a.trans e,p,v⟩

theorem sees (m : Match f g n) (i : Nat) (l : i<n) :
    (run f.toState i).pos∈g.black ↔ (run f.toState i).pos∈f.black := by
  have e := (Fuse.cylinder (s:=g.toState) (t:=f.toState) m.pos m.dir).mp m.reads i l
  exact decide_eq_decide.mp e

theorem includes (m : Match f g n) (h : Covered f n) : f.black⊆g.black := by
  intro p a
  obtain ⟨i,b,v⟩ := h p a
  have t := sees m i b
  rw [v] at t; exact t.mpr a

#print axioms Live.move_to
#print axioms Live.min
#print axioms realize
#print axioms sees
#print axioms includes
end LangtonsAnt.Pigment.Quay
