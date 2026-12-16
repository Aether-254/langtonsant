import NameWheel

/-!
# Multiplicity required of each attainable physical period
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

private theorem unique_length {α : Type} [BEq α] [LawfulBEq α] {x y : List α}
    (hd : x.Nodup) (hs : ∀ a∈x, a∈y) : x.length≤y.length := by
  induction x generalizing y with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨ha,hx⟩ := List.nodup_cons.mp hd
    have hm := hs a List.mem_cons_self
    have he : xs.length≤(y.erase a).length := by
      apply ih hx
      intro b hb
      have hn : b≠a := fun h => ha (h ▸ hb)
      exact (List.mem_erase_of_ne hn).mpr (hs b (List.mem_cons_of_mem a hb))
    have hp := List.length_pos_of_mem hm
    rw [List.length_erase_of_mem hm] at he
    rw [List.length_cons]
    omega

variable {l w : List Bool} {P : Nat}

theorem Joint.frequency (h : Joint l w) :
    w.length≤(shrink l).length*((roster l).count w.length) := by
  have hq := (shrink_size l).mpr h.1
  rw [←names_lengths,List.count_eq_length_filter,List.filter_map,List.length_map]
  apply Nat.le_trans (Nat.le_of_eq h.wheel_price.symm)
  apply Nat.mul_le_mul_left
  apply unique_length (wheel_distinct h.2.1 hq)
  intro u hu
  exact List.mem_filter.mpr ⟨h.wheel_mem hu,beq_iff_eq.mpr (wheel_eq hu)⟩

theorem frequency (h : P∈roster l) :
    P≤(shrink l).length*((roster l).count P) := by
  rw [←names_lengths] at h
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
  exact (names_iff.mp hw).frequency

theorem root_cap (h : P∈roster l) :
    let m := shrink l
    P≤m.length*limit (half m.length) (fee m) := by
  apply Nat.le_trans (frequency h)
  apply Nat.mul_le_mul_left
  rw [List.count_eq_length_filter]
  exact Nat.le_trans (List.length_filter_le _ _) (roster_bound l)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Joint.frequency
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.frequency
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.root_cap
