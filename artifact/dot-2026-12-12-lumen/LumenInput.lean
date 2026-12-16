import LumenTrace
import InletCofinal

/-!
# Install one mark at the record position

The initial edit is invisible up to, but not including, the record
read. The 19-bit field is tested on the original board at that time.
-/
namespace LangtonsAnt.Pigment.Lumen
open Ledger Palette Inlet Bight
open Buoy (place place_inj)
set_option maxHeartbeats 770000
variable {f : FiniteState} {t : Nat} {o p : Point} {r : Direction}

def add (f : FiniteState) (o : Point) := {f with black:=f.black++[o]}
def Local (f : FiniteState) (t : Nat) (r : Direction) (o : Point) :=
  view r o (add f o).toState t

structure High (f : FiniteState) (t : Nat) (r : Direction) (o : Point) : Prop where
  record : Record f.toState t r o
  clear : 2*(radius f:Int)+2<Bight.level r o

theorem High.arrival (a : High f t r o) : Arrival (normalize r o f.toState) t :=
  a.record.arrival a.clear

theorem High.old (a : High f t r o) : o∉f.black :=
  Bight.absent (r:=r) (o:=o) (by have h := a.clear;omega) (Int.le_refl _)

theorem High.invisible (a : High f t r o) : Match f (add f o) t := by
  refine ⟨rfl,rfl,?_⟩
  apply (Fuse.cylinder (s:=(add f o).toState) (t:=f.toState) rfl rfl).mpr
  intro i l
  have v := a.record.past i l
  have e : (run f.toState i).pos≠o := by intro h;rw [h] at v;omega
  apply decide_eq_decide.mpr
  simp [add,e]

theorem High.changed (a : High f t r o) :
    readColor f.toState t=false ∧ readColor (add f o).toState t=true := by
  have u := a.record.endAt
  have v := (a.invisible.pose (Nat.le_refl _)).1.trans u
  unfold readColor
  rw [u,v,board_unchanged_of_avoids,board_unchanged_of_avoids (add f o).toState]
  · exact ⟨decide_eq_false a.old,decide_eq_true (List.mem_append_right _ (List.mem_cons_self ..))⟩
  · intro i l e
    rw [(a.invisible.pose (Nat.le_of_lt l)).1] at e
    have w := a.record.past i l
    rw [e] at w;omega
  intro i l e
  have w := a.record.past i l
  rw [e] at w;omega

theorem High.kept (a : High f t r o) (h : p≠(0,0)) :
    (Local f t r o).board p=(view r o f.toState t).board p := by
  have v : place r o p≠o := fun e => h (place_inj (e.trans (Inlet.zero r o).symm))
  rw [Local,view_bit,view_bit,(Fuse.route (s:=(add f o).toState) (t:=f.toState)
    rfl rfl a.invisible.reads).2.2]
  apply decide_eq_decide.mpr
  simp [add,v]

theorem High.framed (a : High f t r o) : Framed (Local f t r o) := by
  obtain ⟨x,d⟩ := a.invisible.pose (Nat.le_refl _)
  have px := a.arrival.origin
  have pd := a.arrival.east
  rw [normalize_run] at px pd
  refine ⟨?_,?_,?_⟩
  · simp only [Local,view,normalize,rotateState,translate,x] at px ⊢;exact px
  · simp only [Local,view,normalize,rotateState,translate,d] at pd ⊢;exact pd
  intro p h
  rw [Lumen.clear h]
  by_cases e : p=(0,0)
  · rw [e,Local,view_bit,Inlet.zero]
    have y := a.changed.2
    unfold readColor at y
    rw [x,a.record.endAt] at y
    exact y
  rw [a.kept e,view_bit]
  have q : Bight.level r o≤Bight.level r (place r o p) := by rw [shifted];omega
  rw [board_unchanged_of_avoids]
  · rw [decide_eq_false e]
    exact decide_eq_false (Bight.absent (by have z := a.clear;omega) q)
  intro i l y
  have w := a.record.past i l
  rw [y] at w;omega

theorem High.south (a : High f t r o) : (Local f t r o).board (0,-1)=false := by
  have e := a.arrival
  obtain ⟨k,w⟩ := Nat.le.dest e.late
  rw [Nat.add_comm] at w
  subst t
  rw [a.kept (by decide),view,←normalize_run]
  exact e.not_seen

theorem High.iff (q : Probe) (a : High f t r o) :
    Echo (Local f t r o) ↔ Receipt (view r o f.toState t).board := by
  rw [a.framed.reads_iff q]
  have h (p : Point) (m : p∈rear) : p≠(0,0) := by
    intro e;have w := below m;rw [e] at w;exact (by decide : ¬weight (0,0)<0) w
  constructor
  · intro c p m;rw [←a.kept (h p m)];exact c p m
  intro c p m;rw [a.kept (h p m)];exact c p m

theorem High.short (q : Probe) (a : High f t r o) :
    Receipt (view r o f.toState t).board ↔ Fuse.Same (Local f t r o) starter.toState 53 :=
  (a.iff q).symm.trans (a.framed.short q a.south)

#print axioms High.old
#print axioms High.invisible
#print axioms High.changed
#print axioms High.kept
#print axioms High.framed
#print axioms High.south
#print axioms High.iff
#print axioms High.short
end LangtonsAnt.Pigment.Lumen
