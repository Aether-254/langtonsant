import PunchPool

/-!
# Deleting all forced post pairs loses no ordered word or least period
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

def words (l : List Bool) := (thin (shrink l)).map (shortAt (shrink l))

def periods (l : List Bool) := (words l).map List.length

variable {m l w : List Bool} {P : Nat}

theorem representative (hm : Primitive m) (hj : Joint m w) :
    ∃ r k, (r,k)∈thin m ∧ wordAt m (r,k)=w := by
  obtain ⟨_,hw,v,T,hl,h,ht⟩ := hj
  cases he : v.facing (T+anchor m+tick (half m.length) (half m.length)) with
  | east => exact east hm hl h hw ht he
  | north =>
    exact east hm (v.yaw_legit hl) h.yaw hw (ht.rotate .east)
      (by rw [View.yaw_facing,he];rfl)
  | west =>
    exact east hm (v.yaw.yaw_legit (v.yaw_legit hl)) h.yaw.yaw hw
      ((ht.rotate .east).rotate .east) (by rw [View.yaw_facing,View.yaw_facing,he];rfl)
  | south =>
    exact east hm (v.yaw.yaw.yaw_legit (v.yaw.yaw_legit (v.yaw_legit hl))) h.yaw.yaw.yaw hw
      (((ht.rotate .east).rotate .east).rotate .east)
      (by rw [View.yaw_facing,View.yaw_facing,View.yaw_facing,he];rfl)

theorem word_count (l : List Bool) : (words l).length≤count (shrink l) := by
  rw [words,List.length_map]
  exact thin_size _

theorem words_iff : w∈words l ↔ Joint l w := by
  constructor
  · intro h
    obtain ⟨⟨r,k⟩,hr,he⟩ := List.mem_map.mp h
    exact names_iff.mp (List.mem_map.mpr ⟨(r,k),(thin_iff.mp hr).1,he⟩)
  intro h
  obtain ⟨r,k,hr,he⟩ := representative (shrink_primitive h.1) (joint_shrink.mpr h)
  exact List.mem_map.mpr ⟨(r,k),hr,(word_short (thin_iff.mp hr).1).symm.trans he⟩

theorem periods_iff : P∈periods l ↔ OccursWith l P := by
  rw [←roster_iff,←names_lengths,periods]
  simp only [List.mem_map,words_iff,names_iff]

theorem occurs_iff : (periods l).isEmpty=false ↔ Occurs l := by
  constructor
  · intro h
    obtain ⟨P,hp⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.mp h)
    obtain ⟨hq,v,T,hl,hv,_⟩ := periods_iff.mp hp
    exact ⟨hq,v,T,hl,hv⟩
  rintro ⟨hq,v,T,hl,h⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hm,_⟩ := original h hl hq
  have he := periods_iff.mpr ⟨hq,v,T,hl,h,hm⟩
  exact List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem he)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.representative
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.word_count
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.words_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.periods_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.occurs_iff
