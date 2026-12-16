import BightLoop
import BuoyChart

/-!
# A first arrival, viewed in a moving diagonal chart

`level r` uses an inverse quarter-turn. Only the pre-read
colors at t are part of the receipt, not initial colors.
-/
namespace LangtonsAnt.Pigment.Bight
open Palette
open Buoy (place)
set_option maxHeartbeats 750000
variable {s : State} {f : FiniteState} {r : Direction} {p o : Point} {t R : Nat}

def level (r : Direction) (p : Point) := weight (rotatePoint (inverseRotation r) p)
def view (r : Direction) (o : Point) (s : State) (t : Nat) := normalize r o (run s t)

theorem shifted (r : Direction) (o p : Point) :
    level r (place r o p)=level r o+weight p := by
  unfold level place
  rw [rotatePoint_add,rotatePoint_inverse]
  unfold weight addPoint
  omega

theorem bounded (r : Direction) (p : Point) :
    level r p≤2*(norm p:Int) := by
  unfold level
  rw [←norm_rotate (inverseRotation r) p]
  unfold weight norm
  omega

theorem view_bit (r : Direction) (o : Point) (s : State) (t : Nat) (p : Point) :
    (view r o s t).board p=(run s t).board (place r o p) := by
  have iv : inverseRotation (inverseRotation r)=r := by cases r <;> rfl
  have e : subPoint (rotatePoint r p) (negPoint o)=place r o p := by
    apply Prod.ext <;> simp only [subPoint,negPoint,place,addPoint] <;> omega
  simp only [view,normalize,rotateState,translate,iv,e]

theorem view_run (r : Direction) (o : Point) (s : State) (t k : Nat) :
    run (view r o s t) k=view r o s (t+k) := by
  rw [view,normalize_run,←run_add];rfl

theorem depart (r : Direction) (o : Point) (s : State) (t k : Nat) :
    (run s (t+k)).pos=place r o (run (view r o s t) k).pos := by
  have v := congrArg State.pos (pose_run r o (normalize r o (run s t)) k)
  rw [pose_normalize,←run_add] at v
  exact v

structure Edge (s : State) (t : Nat) (r : Direction) (o : Point) : Prop where
  origin : (view r o s t).pos=(0,0)
  facing : (view r o s t).dir=.east
  past : ∀ i<t, level r (run s i).pos<level r o
  receipt : Rear (view r o s t).board

theorem Edge.at_edge (e : Edge s t r o) : (run s t).pos=o := by
  have a := depart r o s t 0
  change (run s t).pos=place r o (view r o s t).pos at a
  rw [a,e.origin]
  cases r <;> apply Prod.ext <;> simp [place,rotatePoint,addPoint]

theorem absent (b : 2*(radius f:Int)<level r o) (a : level r o≤level r p) :
    p∉f.black := by
  intro m
  have h := norm_le (s:=f) (List.mem_cons_of_mem f.pos m)
  have w := bounded r p
  omega

theorem Edge.fresh (e : Edge f.toState t r o) (b : 2*(radius f:Int)<level r o)
    (w : 0≤weight p) : (view r o f.toState t).board p=false := by
  have a : level r o≤level r (place r o p) := by rw [shifted];omega
  rw [view_bit,board_unchanged_of_avoids]
  · exact decide_eq_false (absent b a)
  intro i l h
  have z := e.past i l
  rw [h] at z
  omega

theorem Edge.loop (e : Edge f.toState t r o) (b : 2*(radius f:Int)<level r o) :
    Return (view r o f.toState t) :=
  circle e.origin e.facing e.receipt (e.fresh b (by decide))

theorem Edge.ceiling (e : Edge f.toState t r o) (b : 2*(radius f:Int)<level r o) :
    ∀ i<t+8, level r (run f.toState i).pos≤level r o := by
  intro i l
  by_cases q : i<t
  · exact Int.le_of_lt (e.past i q)
  obtain ⟨k,rfl⟩ := Nat.le.dest (Nat.le_of_not_lt q)
  have a := (inside ((e.loop b).path k (by omega))).1
  rw [depart r o f.toState t k,shifted]
  omega

#print axioms shifted
#print axioms bounded
#print axioms view_bit
#print axioms depart
#print axioms Edge.at_edge
#print axioms Edge.fresh
#print axioms Edge.loop
#print axioms Edge.ceiling
end LangtonsAnt.Pigment.Bight
