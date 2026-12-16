import NameWeight

/-!
# Total cost of the distinct attainable least periods
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

def roots (l : List Bool) := (roster l).eraseDups

variable {l : List Bool} {ps : List Nat} {P k r : Nat}

theorem roots_iff : P∈roots l ↔ OccursWith l P := List.mem_eraseDups.trans roster_iff

theorem root_stride (h : P∈roots l) :
    0<P ∧ 2*half (shrink l).length∣P := by
  have hh := List.mem_eraseDups.mp h
  obtain ⟨⟨r,k⟩,hr,hk⟩ := List.mem_map.mp hh
  obtain ⟨_,_,_,_,hp,_⟩ := pool_sound hr
  subst P
  exact ⟨hp.positive,Nat.dvd_mul_right _ _⟩

theorem budget (hd : ps.Nodup) (h : ∀ P∈ps, OccursWith l P) :
    let m := shrink l
    ps.sum≤m.length*limit (half m.length) (fee m) := by
  have hh := disjoint_charges (q:=(shrink l).length) (ys:=roster l) hd
    (fun p hp => frequency (roster_iff.mpr (h p hp)))
  exact Nat.le_trans hh (Nat.mul_le_mul_left _ (roster_bound l))

theorem total_budget (l : List Bool) :
    let m := shrink l
    (roots l).sum≤m.length*limit (half m.length) (fee m) :=
  budget (dedup_distinct (roster l)) (fun _ h => roots_iff.mp h)

theorem odd_gain (h : (r,k)∈pool (shrink l)) (ho : (shrink l).length%2=1) :
    let m := shrink l
    2*k≤limit (half m.length) (fee m) := by
  let m := shrink l
  have hq : 0<m.length := (pool_sound h).1
  have he : half m.length=m.length := by rw [half,ite_eq_right (by unfold m;omega)]
  have hd : tick (half m.length) k∈roster l := List.mem_map.mpr ⟨(r,k),h,rfl⟩
  have hh := root_cap hd
  change 2*half m.length*k≤m.length*limit (half m.length) (fee m) at hh
  rw [show 2*half m.length*k=m.length*(2*k) by
    rw [he,Nat.mul_comm 2 m.length,Nat.mul_assoc]] at hh
  exact Nat.le_of_mul_le_mul_left hh hq

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.roots_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.root_stride
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.budget
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.total_budget
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.odd_gain
