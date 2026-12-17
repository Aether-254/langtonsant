import RapidVertex

/-!
# The entire deduplicated ordered read roster on a standard phase
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid

open Track.Spindle

private theorem singleton {α : Type} {xs : List α} {x : α} (h : xs.Nodup)
    (hu : ∀ y, y∈xs ↔ y=x) : xs=[x] := by
  cases xs with
  | nil => exact (List.not_mem_nil ((hu x).mpr rfl)).elim
  | cons y ys =>
    have he : y=x := (hu _).mp (List.mem_cons_self ..)
    subst y
    cases ys with
    | nil => rfl
    | cons z zs =>
      have hz : z=x := (hu _).mp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      subst z
      exact ((List.nodup_cons.mp h).1 (List.mem_cons_self ..)).elim

theorem roster (proof : Lock) {l : List Bool} {j : Nat} (h : scan l=some j) :
    Run.reads l=[name j] := by
  apply singleton (Run.reads_nodup l)
  intro w
  exact Run.reads_iff.trans (label_iff proof h)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.roster
