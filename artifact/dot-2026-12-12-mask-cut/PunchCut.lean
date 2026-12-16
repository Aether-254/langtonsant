import PunchGain

/-!
# Operational cutoff for the positive collision scan
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

variable {A B p a : Nat}

theorem cutoff (f : Nat → Bool) (hb : B≤A) :
    (List.range (B+1)).find? f=
      ((List.range (A+1)).find? f).filter (fun j => decide (j≤B)) := by
  have he : List.range (A+1)=
      List.range (B+1) ++ (List.range (A-B)).map (fun x => B+1+x) := by
    rw [←List.range_add,show B+1+(A-B)=A+1 by omega]
  rw [he,List.find?_append]
  cases hh : (List.range (B+1)).find? f with
  | some j =>
    have hj := List.mem_range.mp (List.mem_of_find?_eq_some hh)
    rw [Option.some_or,Option.filter_some,decide_eq_true (by omega : j≤B),ite_eq_left rfl]
  | none =>
    rw [Option.none_or]
    cases hs : ((List.range (A-B)).map (fun x => B+1+x)).find? f with
    | none => rfl
    | some j =>
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hs)
      rw [Option.filter_some,ite_eq_right (by rw [decide_eq_true_eq];omega)]

theorem max_le (m : List Bool) : maxHit m≤limit (half m.length) (fee m) := by
  have hw : width (half m.length) (fee m)≤window (half m.length) (fee m) :=
    Nat.sub_le _ _
  have he : count m≤limit (half m.length) (fee m) :=
    Nat.pow_le_pow_right (by decide) hw
  unfold maxHit
  split <;> omega

def before (s : State) (p a B : Nat) :=
  (List.range (B+1)).find? (candidate s p a)

theorem before_eq (s : State) (hb : B≤limit p a) :
    before s p a B=(firstHit s p a).filter (fun j => decide (j≤B)) :=
  cutoff _ hb

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.cutoff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.max_le
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.before_eq
