import CompassInk

/-!
# Opposite first heading, identical infinite path

On a nonreturning phase one may reverse the initial heading and
complement the initial color. The first outgoing heading is unchanged.
Equalizing the two initial counts uses one off-path site.
-/
namespace LangtonsAnt.Pigment.Compass
open Dial Fuse Seal Meter SpanRay Pocket
set_option maxHeartbeats 0
variable {i : Fin 104} {R c : Nat} {p q : Point} {f g : FiniteState}

structure Doubles (R c : Nat) (f g : FiniteState) : Prop where
  left : f.black.Nodup
  right : g.black.Nodup
  lenL : f.black.length=c
  lenR : g.black.length=c
  boxL : Bounded f.toState R
  boxR : Bounded g.toState R
  trace : TraceEq f.toState g.toState
  flip : f.dir.right.right=g.dir
  good : Immediate f.toState

private theorem opposite (d : Direction) : d≠d.right.right := by cases d <;> decide

theorem Doubles.different (h : Doubles R c f g) : f.dir≠g.dir := by
  rw [←h.flip]
  exact opposite _

theorem Doubles.bad (h : Doubles R c f g) : ¬Immediate g.toState := by
  obtain ⟨i,a⟩ := h.good
  rintro ⟨j,b⟩
  apply h.different
  apply h.trace.initial.mp
  rw [←a.periodic 0,←b.periodic 0]
  exact h.trace.reads (by omega)

private theorem flip_turn {a b : Bool} (e : a≠b) (d : Direction) :
    turn a d=turn b d.right.right := by
  cases d <;> cases a <;> cases b <;> first | rfl | contradiction

theorem switch_pair (last : Last i) (fit : Pocket.Fits i R)
    (x : Near (point i) R p) (y : Near (point i) R q)
    (left : p=point i ∨ ¬Zone i.val p) (right : q=point i ∨ ¬Zone i.val q)
    (a : p=point i ↔ point i∈mask i) (b : q=point i ↔ point i∉mask i) :
    ∃ f g, Doubles R (price i) f g := by
  have good := fill_good left a
  refine ⟨shape i (p::rest i),⟨q::rest i,point i,(dir i).right.right⟩,
    fill_unique left,fill_unique right,rfl,rfl,fill_near fit x _,fill_near fit y _,?_,rfl,
    ⟨i,good⟩⟩
  apply trace_iff.mpr
  refine ⟨rfl,?_,?_⟩
  · change turn (black (p::rest i) (point i)) (dir i)=
      turn (black (q::rest i) (point i)) (dir i).right.right
    apply flip_turn
    intro e
    have u := (Bool.eq_iff_iff.mp e)
    simp only [black,decide_eq_true_eq,List.mem_cons,rest_mem,ne_eq,not_true_eq_false,
      false_and,or_false,eq_comm (a:=point i) (b:=p),eq_comm (a:=point i) (b:=q),a,b] at u
    exact iff_not_self u
  intro k l
  have word : Reads i (black (p::rest i)) := good
  change black (p::rest i) (run (Dial.candidate i (black (p::rest i))) k).pos=
    black (q::rest i) (run (Dial.candidate i (black (p::rest i))) k).pos
  have e : (run (Dial.candidate i (black (p::rest i))) k).pos=(run (face i) k).pos := by
    rw [(word.pose k).1,face,←run_add]
  rw [e]
  have ne : (run (face i) k).pos≠point i :=
    fun r => last (tail_zone.mpr ⟨k,l,r⟩)
  rw [fill_color left (zone_visited i k) ne,fill_color right (zone_visited i k) ne]

theorem doubles (last : Last i) (fit : Pocket.Fits i R) (size : 3≤R) :
    ∃ f g, Doubles R (price i) f g := by
  obtain ⟨q,y,v⟩ := spare size i
  have x : Near (point i) R (point i) := by unfold Near;omega
  have ne : q≠point i := fun eq => v (Or.inl ⟨i,Nat.le_refl _,eq.symm⟩)
  by_cases e : point i∈mask i
  · exact switch_pair last fit x y (Or.inl rfl) (Or.inr v) (by simp [e]) (by simp [e,ne])
  exact switch_pair last fit y x (Or.inr v) (Or.inl rfl) (by simp [e,ne]) (by simp [e])

#print axioms Doubles.different
#print axioms Doubles.bad
#print axioms switch_pair
#print axioms doubles
end LangtonsAnt.Pigment.Compass
