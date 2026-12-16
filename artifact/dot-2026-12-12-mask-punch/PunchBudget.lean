import PunchNames

/-!
# Charging the full spectrum to a compressed list of ordered roots
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

private theorem size_in {xs ys : List (List Bool)} (hd : xs.Nodup)
    (hs : ∀ w∈xs, w∈ys) : xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons w xs ih =>
    obtain ⟨hw,ht⟩ := List.nodup_cons.mp hd
    have hm := hs w List.mem_cons_self
    have he : xs.length≤(ys.erase w).length := by
      apply ih ht
      intro u hu
      have hn : u≠w := fun h => hw (h ▸ hu)
      exact (List.mem_erase_of_ne hn).mpr (hs u (List.mem_cons_of_mem w hu))
    have hp := List.length_pos_of_mem hm
    rw [List.length_erase_of_mem hm] at he
    rw [List.length_cons]
    omega

variable {l : List Bool} {ps : List Nat} {P : Nat} {xs : List (List Bool)}

theorem charge_list (hc : ∀ w, Joint l w → w∈xs) (hp : OccursWith l P) :
    P≤(shrink l).length*((xs.map List.length).count P) := by
  have hn := roster_iff.mpr hp
  rw [←names_lengths] at hn
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hn
  have h := names_iff.mp hw
  have hq := (shrink_size l).mpr h.1
  rw [List.count_eq_length_filter,List.filter_map,List.length_map]
  apply Nat.le_trans (Nat.le_of_eq h.wheel_price.symm)
  apply Nat.mul_le_mul_left
  apply size_in (wheel_distinct h.2.1 hq)
  intro u hu
  exact List.mem_filter.mpr ⟨hc u (names_iff.mp (h.wheel_mem hu)),beq_iff_eq.mpr (wheel_eq hu)⟩

theorem slots (hc : ∀ w, Joint l w → w∈xs) (hd : ps.Nodup)
    (h : ∀ P∈ps, OccursWith l P) : ps.sum≤(shrink l).length*xs.length := by
  have he := disjoint_charges (q:=(shrink l).length) (ys:=xs.map List.length) hd
    (fun P hp => charge_list hc (h P hp))
  rwa [List.length_map] at he

theorem compressed_frequency (hp : OccursWith l P) :
    P≤(shrink l).length*((periods l).count P) :=
  charge_list (fun _ h => words_iff.mpr h) hp

theorem compressed_price (hp : OccursWith l P) : P≤(shrink l).length*count (shrink l) := by
  apply Nat.le_trans (compressed_frequency hp)
  apply Nat.mul_le_mul_left
  rw [List.count_eq_length_filter]
  have he : (periods l).length≤count (shrink l) := by
    rw [periods,List.length_map];exact word_count l
  exact Nat.le_trans (List.length_filter_le _ _) he

theorem compressed_budget (hd : ps.Nodup) (h : ∀ P∈ps, OccursWith l P) :
    ps.sum≤(shrink l).length*count (shrink l) :=
  Nat.le_trans (slots (fun _ he => words_iff.mpr he) hd h) (Nat.mul_le_mul_left _ (word_count l))

theorem compressed_total (l : List Bool) :
    (roots l).sum≤(shrink l).length*count (shrink l) :=
  compressed_budget (dedup_distinct (roster l)) (fun _ h => roots_iff.mp h)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.charge_list
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.slots
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.compressed_frequency
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.compressed_price
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.compressed_budget
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.compressed_total
