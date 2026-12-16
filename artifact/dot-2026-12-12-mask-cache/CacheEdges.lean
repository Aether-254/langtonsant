import WeaveStamp
import ChartSolver

/-!
# Caching the entire bounded edge map, including undefined entries
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache

open Punch.Bright Chart

abbrev Edges := Array (Option Nat)

def edge (a : Edges) (z : Nat) := a[z]?.getD none

def init (m : List Bool) : Edges := Array.ofFn fun z : Fin (card m) => advance m z.val

/-- Optional external edge array. Size, defined and undefined entries are
    all checked; pointers outside the array are never accepted. -/
def linked (m : List Bool) (a : Edges) :=
  a.size==card m && (List.range (card m)).all (fun z => edge a z==advance m z)

variable {m : List Bool} {a : Edges} {z : Nat}

theorem absent (hz : card m≤z) : advance m z=none := by
  cases he : advance m z with
  | none => rfl
  | some y => exact (Nat.not_lt_of_ge hz (closed m z y he).1).elim

theorem saved (m : List Bool) : edge (init m)=advance m := by
  funext z
  by_cases hz : z<card m
  · simp [edge,init,hz]
  simp [edge,init,hz,absent (Nat.le_of_not_gt hz)]

theorem linked_iff : linked m a=true ↔ a.size=card m ∧ edge a=advance m := by
  simp only [linked,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range]
  refine ⟨fun ⟨hs,he⟩ => ⟨hs,funext fun z => ?_⟩,fun ⟨hs,he⟩ => ⟨hs,fun z _ => congrFun he z⟩⟩
  by_cases hz : z<card m
  · exact he z hz
  rw [absent (Nat.le_of_not_gt hz),edge,Array.getElem?_eq_none (by omega)]
  rfl

theorem supplied (m : List Bool) : linked m (init m)=true :=
  linked_iff.mpr ⟨by simp [init],saved m⟩

theorem bounds (h : linked m a=true) {y : Nat} (he : edge a z=some y) :
    z<card m ∧ y<card m := by
  rw [(linked_iff.mp h).2] at he
  exact closed m _ _ he

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache.absent
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache.saved
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache.linked_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache.supplied
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache.bounds
