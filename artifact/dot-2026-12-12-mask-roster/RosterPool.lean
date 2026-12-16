import RosterSuffix

/-!
# All successful first-hit indices, with their individual return strides
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

def entry (m : List Bool) (r : Nat) :=
  (attempt m (half m.length) (fee m) (anchor m) r).map (fun k => (r,k))

def pool (m : List Bool) : List (Nat × Nat) :=
  if m.contains true && allowed m 0 && allowed m 1 then
    (List.range (limit (half m.length) (fee m))).filterMap (entry m)
  else []

variable {m : List Bool} {r k : Nat}

theorem pool_size (m : List Bool) : (pool m).length≤limit (half m.length) (fee m) := by
  unfold pool
  split
  · exact Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_of_eq List.length_range)
  exact Nat.zero_le _

theorem pool_iff :
    (r,k)∈pool m ↔ true∈m ∧ admissible m 0 ∧ admissible m 1 ∧
      r<limit (half m.length) (fee m) ∧ attempt m (half m.length) (fee m) (anchor m) r=some k := by
  unfold pool
  split
  · next hh =>
    rw [Bool.and_eq_true,Bool.and_eq_true,List.contains_iff_mem,allowed_iff,allowed_iff] at hh
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨x,hx,he⟩
      obtain ⟨j,hj,he⟩ := Option.map_eq_some_iff.mp he
      change (x,j)=(r,k) at he
      cases he
      exact ⟨hh.1.1,hh.1.2,hh.2,List.mem_range.mp hx,hj⟩
    rintro ⟨_,_,_,hr,hk⟩
    exact ⟨r,List.mem_range.mpr hr,by rw [entry,hk];rfl⟩
  next hh =>
    rw [Bool.and_eq_true,Bool.and_eq_true,List.contains_iff_mem,allowed_iff,allowed_iff] at hh
    constructor
    · intro h;contradiction
    rintro ⟨hm,hb,hc,_⟩
    exact (hh ⟨⟨hm,hb⟩,hc⟩).elim

theorem selected_in_pool (h : seek m=some (r,k)) : (r,k)∈pool m := by
  obtain ⟨hm,hr,hk⟩ := picked h
  have ho := (decides_iff m).mp (by rw [decides,h];rfl)
  exact pool_iff.mpr ⟨hm,price ho 0,price ho 1,hr,hk⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.pool_size
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.pool_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.selected_in_pool
