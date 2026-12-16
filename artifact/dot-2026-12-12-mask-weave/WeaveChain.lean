import WeaveJoin

/-!
# Reading the P-bit panel from tables or explicit vertex lists
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave

/-- Read at most n successive source indices, stopping at a missing edge.
    A full list at a specified limit is not by itself a certificate. -/
def chain (f : Nat → Option Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,z => z::(match f z with
    | none => []
    | some y => chain f n y)

variable {f : Nat → Option Nat} {x : Nat → Nat} {m : List Bool} {z k : Nat}

theorem route (hx : Path f x) (k : Nat) : chain f k (x 0)=(List.range k).map x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [chain,hx 0]
    have ht := ih (shift_path hx 1)
    change chain f k (x 1)=_ at ht
    rw [show k+1=1+k by omega,List.range_add,List.map_append,List.map_map]
    simp only [ht,List.range_one,List.map_singleton,List.singleton_append,Function.comp_def]

theorem via_walk (hx : Path f x) (k : Nat) :
    chain f k (x 0)=(List.range k).map fun i => (walk f (x 0) i).getD (x 0) := by
  rw [route hx]
  apply List.map_congr_left
  intro i _
  rw [follows_walk hx];rfl


end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.route
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.via_walk
