import CompassProbe

/-!
# Exact infinite position cylinders

For arbitrary boards, the complete sequence of positions fixes the
first outgoing direction and every initial bit at a positive-time
visit. In particular any return to the starting site removes the
only possible ambiguity in the initial heading.
-/
namespace LangtonsAnt.Pigment.Compass
open Fuse
set_option maxHeartbeats 0
variable {s t : State} {n : Nat}

theorem trace_steps (h : TraceEq s t) (n : Nat) : steps s n=steps t n := by
  simp only [steps,List.map_inj_left]
  exact fun j _ => h j

theorem same_tail (h : TraceEq s t) (k : Nat) :
    Same (run s 1) (run t 1) k := by
  intro j _
  unfold readColor
  rw [←run_add,←run_add]
  exact h.reads (by omega)

private theorem flip_iff (a b : Board) (p q : Point) :
    flip a p q=flip b p q ↔ a q=b q := by
  by_cases e : q=p
  · rw [e];simp
  rw [flip_other _ e,flip_other _ e]

theorem trace_iff :
    TraceEq s t ↔ s.pos=t.pos ∧ (step s).dir=(step t).dir ∧
      ∀ k, 0<k → s.board (run s k).pos=t.board (run s k).pos := by
  constructor
  · intro h
    have a : s.pos=t.pos := h 0
    have d := h.arrival (show 0<1 by omega)
    refine ⟨a,d,?_⟩
    intro k l
    have y := (cylinder (n:=k) (h 1) d).mp (same_tail h k) (k-1) (by omega)
    rw [←run_add,show 1+(k-1)=k by omega,←h k] at y
    change flip s.board s.pos _=flip t.board t.pos _ at y
    rw [a,flip_iff] at y
    exact y
  rintro ⟨a,d,m⟩ k
  cases k with
  | zero => exact a
  | succ j =>
    have b : (run t 1).pos=(run s 1).pos := by
      change move t.pos (step t).dir=move s.pos (step s).dir
      rw [d,a]
    have c : Same (run t 1) (run s 1) j := by
      apply (cylinder b d.symm).mpr
      intro k _
      rw [←run_add]
      change flip t.board t.pos _=flip s.board s.pos _
      rw [a,flip_iff]
      exact (m _ (by omega)).symm
    rw [show j+1=1+j by omega,run_add,run_add]
    exact (route b d.symm c).1.symm

theorem TraceEq.heading (h : TraceEq s t) (e : ∃ k, 0<k ∧ (run s k).pos=s.pos) :
    s.dir=t.dir := by
  obtain ⟨k,l,q⟩ := e
  obtain ⟨a,_,m⟩ := trace_iff.mp h
  apply h.initial.mp
  change s.board s.pos=t.board t.pos
  rw [←a,←q,m _ l]

theorem TraceEq.continuation (h : TraceEq s t) {P : Nat} {v : Point} (a : HighwayFrom s 0 P v) :
    HighwayFrom t 1 P v := (h.translated a).pose

#print axioms trace_steps
#print axioms same_tail
#print axioms trace_iff
#print axioms TraceEq.heading
#print axioms TraceEq.continuation
end LangtonsAnt.Pigment.Compass
