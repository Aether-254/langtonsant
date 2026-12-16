import BrightInk

/-!
# Every interior mark contributes two fresh slots in each complete stride
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright

variable {p a j i n t : Nat} {m : List Bool}

theorem interior (hj : j+1<gaps p a)
    (hl : tick p j+1<i) (hu : i+1<tick p (j+1)) :
    i<window p a ∧ i∉Causal.holesAll p a := by
  obtain ⟨ha,hp,hw⟩ := posts_fit hj
  refine ⟨by omega,?_⟩
  intro h
  rcases List.mem_append.mp h with he|he
  · obtain ⟨k,_,hk⟩ := in_pairs.mp he
    by_cases hb : k≤j
    · have := tick_mono p hb
      omega
    have := tick_mono p (show j+1≤k by omega)
    omega
  obtain ⟨k,_,rfl⟩ := Causal.extra_iff.mp he
  have := Causal.last_pos (p:=p) (by omega) k
  by_cases hb : k+1≤j
  · have := tick_mono p hb
    omega
  have := tick_mono p (show j+1≤k+1 by omega)
  omega

theorem mark_cycle (m : List Bool) (t j : Nat) :
    mark m (tick (half m.length) j+t)=mark m t := by
  have he : m.length∣tick (half m.length) j :=
    Nat.dvd_trans (half_dvd _) (Nat.dvd_mul_right _ _)
  rw [mark,Nat.add_comm (tick _ _),←Nat.add_assoc]
  exact (cyclic m).of_dvd he _

theorem interior_pair (ht : mark m t=true) (hl : 2≤t)
    (hu : t+2<2*half m.length)
    (hi : i∈pairs (half m.length) (gaps (half m.length) (fee m)-1)) :
    i+t∈extra m := by
  obtain ⟨j,hj,hp⟩ := in_pairs.mp hi
  let p := half m.length
  have hm : mark m (tick p j+t)=true := (mark_cycle m t j).trans ht
  have h1 : tick p j+1<i+t := by unfold p;omega
  have h2 : i+t+1<tick p (j+1) := by rw [tick_succ];unfold p;omega
  obtain ⟨hw,hb⟩ := interior (a:=fee m) (by unfold p;omega) h1 h2
  exact extra_iff.mpr ⟨hw,hb,tick p j+t,hm,by unfold p;omega⟩

theorem shifted {xs : List Nat} (h : xs.Nodup) (t : Nat) :
    (xs.map fun i => i+t).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons i xs ih =>
    obtain ⟨hn,hh⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hh⟩
    intro he
    obtain ⟨j,hj,hji⟩ := List.mem_map.mp he
    exact hn ((Nat.add_right_cancel hji) ▸ hj)

theorem sub_count {xs ys : List Nat} (hx : xs.Nodup)
    (h : ∀ i∈xs, i∈ys) : xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hx
    have hm := h i List.mem_cons_self
    have he : xs.length≤(ys.erase i).length := by
      apply ih ht
      intro j hj
      have hn : j≠i := fun e => hi (e ▸ hj)
      exact (List.mem_erase_of_ne hn).mpr (h j (List.mem_cons_of_mem i hj))
    have hp := List.length_pos_of_mem hm
    rw [List.length_erase_of_mem hm] at he
    rw [List.length_cons]
    omega

theorem interior_count (ht : mark m t=true) (hl : 2≤t)
    (hu : t+2<2*half m.length) :
    2*(gaps (half m.length) (fee m)-1)≤saving m := by
  have hx := pairs_distinct (p:=half m.length) (by omega)
    (gaps (half m.length) (fee m)-1)
  have hs : ∀ i∈(pairs (half m.length) (gaps (half m.length) (fee m)-1)).map
      (fun j => j+t), i∈extra m := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact interior_pair ht hl hu hj
  have hh := sub_count (shifted hx t) hs
  rwa [List.length_map,pairs_length] at hh

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.interior
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.mark_cycle
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.interior_pair
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.shifted
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.sub_count
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.interior_count
