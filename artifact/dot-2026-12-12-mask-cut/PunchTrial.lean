import PunchCut

/-!
# Shortening the first match scan removes no successful entry
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

def examine (m : List Bool) (r : Nat) (hit : Option Nat) : Option Nat :=
  let p := half m.length
  let a := fee m
  let f := seed p a r
  match hit with
  | none => none
  | some k =>
    if physical f p a k && seen (boxed f) m (anchor m) (tick p k) then some k else none

def limited (m : List Bool) (r : Nat) :=
  examine m r (before (chosen m r) (half m.length) (fee m) (maxHit m))

theorem examine_filter (m : List Bool) (r B : Nat) (hit : Option Nat) :
    examine m r (hit.filter fun j => decide (j≤B))=
      (examine m r hit).filter (fun j => decide (j≤B)) := by
  cases hit with
  | none => rfl
  | some j =>
    by_cases hj : j≤B
    · simp only [Option.filter_some,decide_eq_true hj,ite_true,examine]
      split <;> first | rfl | simp [Option.filter_some,hj]
    simp only [Option.filter_some,decide_eq_false hj,Bool.false_eq_true,ite_false,examine]
    split <;> first | rfl | simp [Option.filter_some,hj]

theorem limited_eq (m : List Bool) (r : Nat) :
    limited m r=
      (attempt m (half m.length) (fee m) (anchor m) r).filter
        (fun j => decide (j≤maxHit m)) := by
  rw [limited,before_eq _ (max_le m),examine_filter]
  rfl

theorem limited_exact {l : List Bool} {r : Nat}
    (hm : true∈shrink l) (he : admissible (shrink l) 0) (ho : admissible (shrink l) 1)
    (hr : r<limit (half (shrink l).length) (fee (shrink l))) :
    let m := shrink l
    limited m r=attempt m (half m.length) (fee m) (anchor m) r := by
  dsimp only
  rw [limited_eq]
  cases hx : attempt (shrink l) (half (shrink l).length) (fee (shrink l))
      (anchor (shrink l)) r with
  | none => rfl
  | some k =>
    have hh := hit_limit (l:=l) (r:=r) (k:=k) (pool_iff.mpr ⟨hm,he,ho,hr,hx⟩)
    rw [Option.filter_some,decide_eq_true hh,ite_eq_left rfl]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.examine_filter
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.limited_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.limited_exact
