import SealTable

/-!
# First uses of the fourteen new marks, relative to the exit

The table is in the order of the publicly certified seal offsets.
These are first queries, not just upper bounds on some returns.
-/
namespace LangtonsAnt.Pigment.Graft
open Seal
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

def schedule : List ((Nat × Nat) × Nat) :=
  [((0,1),1), ((0,3),77), ((0,4),76), ((1,4),10), ((1,6),74),
   ((2,4),8), ((2,5),9), ((2,6),56), ((2,7),73), ((3,5),19),
   ((3,7),55), ((4,7),25), ((4,8),52), ((5,9),51)]

def firstUse (a : (Nat × Nat) × Nat) : Bool :=
  let p := Seal.offset a.1.1 a.1.2
  decide (a.2<78) && ((puppet a.2).1==p) &&
    (List.range a.2).all fun i => !((puppet i).1==p)

theorem schedule_ok : schedule.map Prod.fst=dots ∧ schedule.all firstUse=true := by
  decide +kernel

theorem at_schedule {u : Nat × Nat} {k : Nat} (a : (u,k)∈schedule) :
    k<78 ∧ (puppet k).1=Seal.offset u.1 u.2 ∧
      ∀ j<k, (puppet j).1≠Seal.offset u.1 u.2 := by
  have t := List.all_eq_true.mp schedule_ok.2 _ a
  simp only [firstUse,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
    List.mem_range,Bool.not_eq_true',beq_eq_false_iff_ne] at t
  exact ⟨t.1.1,t.1.2,t.2⟩

#print axioms schedule_ok
#print axioms at_schedule
end LangtonsAnt.Pigment.Graft
