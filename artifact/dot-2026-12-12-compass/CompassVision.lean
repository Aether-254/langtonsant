import CompassFalse
import PocketData

/-!
# Executable tests using only motions

For a supplied heading, decode all turns directly. For unknown
heading, infer the first color from a return. The latter screen
detects precisely the immediate canonical paths having a return
with its outgoing move observed.
-/
namespace LangtonsAnt.Pigment.Compass
open Fuse Meter SpanRay
set_option maxHeartbeats 0
variable {s : State} {R n : Nat}

def oriented (R n : Nat) (d : Direction) (xs : List Point) : Bool :=
  Pocket.screen R (decode xs n (color d (bearing (visit xs 0) (visit xs 1))))

def blind (R n : Nat) (xs : List Point) : Bool :=
  (List.range n).any fun k =>
    decide (First xs k) && Pocket.screen R (decode xs n (!corner xs k))

def Back (s : State) (n : Nat) : Prop := ∃ k, 0<k ∧ k<n ∧ (run s k).pos=s.pos

theorem oriented_iff (l : Pocket.budget R≤n) (box : Bounded s R) :
    oriented R n s.dir (steps s n)=true ↔ Immediate s := by
  unfold oriented
  have e : decode (steps s n) n (color s.dir
      (bearing (visit (steps s n) 0) (visit (steps s n) 1)))=sample s n := by
    by_cases k : n=0
    · subst n;simp [sample,decode]
    rw [clue s.dir rfl (by omega),complete]
  rw [e]
  exact Pocket.identifies Pocket.plan l box

theorem blind_iff (l : Pocket.budget R≤n) (box : Bounded s R) :
    blind R n (steps s n)=true ↔ Immediate s ∧ Back s n := by
  simp only [blind,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨k,a,h,b⟩
    rw [first_color a h,complete] at b
    have e := h.2.1
    rw [observed (by omega),observed (by omega),run_zero] at e
    exact ⟨(Pocket.identifies Pocket.plan l box).mp b,k,h.1,a,e⟩
  rintro ⟨x,y⟩
  obtain ⟨k,u,v⟩ := first_exists y
  refine ⟨k,u,v,?_⟩
  rw [first_color u v,complete]
  exact (Pocket.identifies Pocket.plan l box).mpr x

theorem blind_small (data : ReturnPlan) (small : R≤3) (l : Pocket.budget R≤n)
    (box : Bounded s R) : blind R n (steps s n)=true ↔ Immediate s := by
  rw [blind_iff l box]
  apply and_iff_left_of_imp
  intro h
  have e : R=3 := Nat.le_antisymm small (Pocket.minimum Pocket.capacities box h)
  subst R
  change 131≤n at l
  obtain ⟨k,a,b,c⟩ := comes_back Pocket.capacities data box h
  exact ⟨k,a,by omega,c⟩

#print axioms oriented_iff
#print axioms blind_iff
#print axioms blind_small
end LangtonsAnt.Pigment.Compass
