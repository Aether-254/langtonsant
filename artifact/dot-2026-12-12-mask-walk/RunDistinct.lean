import RunRoster

/-!
# The read roster has no duplicate strings even before deduplication
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run

open Punch.Bright

variable {l : List Bool} {xs : List Nat}

theorem map_distinct {α : Type} {f : Nat × Nat → α} (hd : xs.Nodup)
    (hi : ∀ z k y j, Accept (shrink l) z k → Accept (shrink l) y j →
      f (z,k)=f (y,j) → z=y) :
    ((xs.filterMap (entry (shrink l))).map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons z xs ih =>
    obtain ⟨hn,hh⟩ := List.nodup_cons.mp hd
    rw [List.filterMap_cons]
    cases hx : entry (shrink l) z with
    | none => exact ih hh
    | some q =>
      obtain ⟨r,k⟩ := q
      obtain ⟨rfl,ha⟩ := entry_iff.mp hx
      dsimp only
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih hh⟩
      intro he
      obtain ⟨⟨y,j⟩,hy,ht⟩ := List.mem_map.mp he
      obtain ⟨u,hu,hb⟩ := List.mem_filterMap.mp hy
      obtain ⟨rfl,hc⟩ := entry_iff.mp hb
      exact hn ((hi _ _ _ _ hc ha ht) ▸ hu)

theorem rows_nodup (l : List Bool) : (rows l).Nodup := by
  have h := map_distinct (l:=l) (xs:=List.range (card (shrink l))) (f:=id)
    List.nodup_range (fun _ _ _ _ _ _ he => congrArg Prod.fst he)
  rwa [List.map_id] at h

theorem keys_nodup (l : List Bool) : ((rows l).map Prod.fst).Nodup :=
  map_distinct List.nodup_range (fun _ _ _ _ _ _ he => he)

theorem reads_nodup (l : List Bool) : (reads l).Nodup := by
  apply map_distinct List.nodup_range
  intro z k y j hz hy he
  have hq := hz.sound.2.1
  rw [output_eq hz,output_eq hy] at he
  exact (injective (shrink_primitive hq) hz hy he).1

theorem sizes (l : List Bool) :
    (reads l).length=(rows l).length ∧ (periods l).length=(rows l).length ∧
    (rows l).length≤card (shrink l) :=
  ⟨List.length_map _,List.length_map _,Nat.le_trans (List.length_filterMap_le _ _)
    (Nat.le_of_eq List.length_range)⟩

theorem spectrum (l : List Bool) : (reads l).map List.length=periods l := by
  rw [reads,List.map_map,periods]
  apply List.map_congr_left
  rintro ⟨z,k⟩ h
  rw [Function.comp_apply,output_eq (rows_iff.mp h)]
  exact label_size _ _ _

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.map_distinct
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.rows_nodup
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.keys_nodup
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.reads_nodup
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.sizes
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.spectrum
