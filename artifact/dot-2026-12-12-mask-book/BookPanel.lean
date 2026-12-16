import BookSupply

/-!
# Every ordered read root and every least period survives any covering codebook
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book

def words (b : Book) (l : List Bool) := (b.stock (shrink l)).map (shortAt (shrink l))

def periods (b : Book) (l : List Bool) := (b.words l).map List.length

variable {m l w : List Bool} {P : Nat}

theorem representative (b : Book) (hm : Primitive m) (hj : Joint m w) :
    ∃ r k, (r,k)∈b.stock m ∧ wordAt m (r,k)=w := by
  obtain ⟨_,hw,v,T,hl,h,ht⟩ := hj
  cases he : v.facing (T+anchor m+tick (half m.length) (half m.length)) with
  | east => exact b.east hm hl h hw ht he
  | north =>
    exact b.east hm (v.yaw_legit hl) h.yaw hw (ht.rotate .east)
      (by rw [View.yaw_facing,he];rfl)
  | west =>
    exact b.east hm (v.yaw.yaw_legit (v.yaw_legit hl)) h.yaw.yaw hw
      ((ht.rotate .east).rotate .east) (by rw [View.yaw_facing,View.yaw_facing,he];rfl)
  | south =>
    exact b.east hm (v.yaw.yaw.yaw_legit (v.yaw.yaw_legit (v.yaw_legit hl))) h.yaw.yaw.yaw hw
      (((ht.rotate .east).rotate .east).rotate .east)
      (by rw [View.yaw_facing,View.yaw_facing,View.yaw_facing,he];rfl)

theorem word_count (b : Book) (l : List Bool) : (b.words l).length≤b.card (shrink l) := by
  rw [words,List.length_map]
  exact b.stock_size _

variable (b : Book)

theorem words_iff : w∈b.words l ↔ Joint l w := by
  constructor
  · intro h
    obtain ⟨⟨r,k⟩,hr,he⟩ := List.mem_map.mp h
    exact names_iff.mp (List.mem_map.mpr ⟨(r,k),(stock_iff.mp hr).1,he⟩)
  intro h
  obtain ⟨r,k,hr,he⟩ := b.representative (shrink_primitive h.1) (joint_shrink.mpr h)
  exact List.mem_map.mpr ⟨(r,k),hr,(word_short (stock_iff.mp hr).1).symm.trans he⟩

theorem periods_iff : P∈b.periods l ↔ OccursWith l P := by
  rw [←roster_iff,←names_lengths,periods]
  simp only [List.mem_map,b.words_iff,names_iff]

theorem occurs_iff : (b.periods l).isEmpty=false ↔ Occurs l := by
  constructor
  · intro h
    obtain ⟨P,hp⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.mp h)
    obtain ⟨hq,v,T,hl,hv,_⟩ := (b.periods_iff).mp hp
    exact ⟨hq,v,T,hl,hv⟩
  rintro ⟨hq,v,T,hl,h⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hm,_⟩ := original h hl hq
  have he := (b.periods_iff).mpr ⟨hq,v,T,hl,h,hm⟩
  exact List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem he)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.representative
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.word_count
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.words_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.periods_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.occurs_iff
