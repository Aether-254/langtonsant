import RosterTrace

/-!
# Exact list of primitive read words at the given record phase
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

def shortAt (m : List Bool) (z : Nat × Nat) :=
  reroot (panel (chosen m z.1) (tick (half m.length) z.2)) (stampAt m z.2)

def names (l : List Bool) : List (List Bool) :=
  let m := shrink l
  (pool m).map (shortAt m)

def recognizes (l w : List Bool) := (names l).contains w

variable {l w : List Bool}

theorem mapped (l : List Bool) :
    names l=(pool (shrink l)).map (wordAt (shrink l)) := by
  apply List.map_congr_left
  rintro ⟨r,k⟩ h
  exact (word_short h).symm

theorem names_size (l : List Bool) :
    let m := shrink l
    (names l).length≤limit (half m.length) (fee m) := by
  rw [mapped,List.length_map]
  exact pool_size _

theorem names_lengths (l : List Bool) : (names l).map List.length=roster l := by
  rw [mapped,List.map_map]
  apply List.map_congr_left
  rintro ⟨r,k⟩ _
  exact word_length _ _ _

theorem names_iff : w∈names l ↔ Joint l w := by
  rw [mapped,List.mem_map]
  constructor
  · rintro ⟨⟨r,k⟩,hr,rfl⟩
    obtain ⟨hq,hl,h,_⟩ := pool_witness hr
    obtain ⟨hw,ht⟩ := word_timed hr (shrink_primitive hq)
    exact ⟨hq,hw,_,_,hl,h,ht⟩
  intro hj
  obtain ⟨r,k,hr,hk⟩ := joint_index (shrink_primitive hj.1) (joint_shrink.mpr hj)
  exact ⟨(r,k),hr,hk⟩

theorem recognizes_iff : recognizes l w=true ↔ Joint l w :=
  List.contains_iff_mem.trans names_iff

theorem recognizes_late : recognizes l w=true ↔ LateJoint l w :=
  recognizes_iff.trans late_joint_iff.symm

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.mapped
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.names_size
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.names_lengths
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.names_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.recognizes_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.recognizes_late
