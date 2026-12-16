import CacheStamps

/-!
# End-to-end cached negative verification, with or without supplied edge data
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache

open Punch.Bright Chart
attribute [local irreducible] Local

/-- The input is the literal mask and the proposed chart. Refuse malformed
    dimensions before requesting the edge array. -/
def test (l : List Bool) (t : Table) :=
  let m := shrink l
  if t.size=card m then
    let a := init m
    sweep m (edge a) t
  else false

/-- Optional supplied cache: reject a bad graph even if some other graph
    would refute the mask. -/
def external (l : List Bool) (a : Edges) (t : Table) :=
  let m := shrink l
  if t.size=card m && linked m a then sweep m (edge a) t else false

variable {l : List Bool} {t : Table} {a : Edges}

theorem fallback (l : List Bool) (t : Table) :
    test l t=Chart.verify (shrink l) t := by
  by_cases hs : t.size=card (shrink l)
  · simp only [test,hs,ite_true,saved,sweep_eq]
  simp [test,hs,Chart.verify]

theorem external_iff : external l a t=true ↔
    linked (shrink l) a=true ∧ Chart.verify (shrink l) t=true := by
  unfold external
  dsimp only
  split
  · next h =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    rw [(linked_iff.mp h.2).2,sweep_eq,and_iff_right h.2]
  next h =>
    constructor
    · intro hh;contradiction
    rintro ⟨ha,ht⟩
    exact (h (by simp [ha,(Chart.verify_iff.mp ht).1])).elim

theorem external_eq (l : List Bool) (a : Edges) (t : Table) :
    external l a t=(linked (shrink l) a && test l t) := by
  apply Bool.eq_iff_iff.mpr
  rw [external_iff,Bool.and_eq_true,fallback]

theorem reject (h : test l t=true) : ¬Occurs l :=
  Chart.reject ((fallback l t) ▸ h)

theorem complete (l : List Bool) : (¬Occurs l) ↔ ∃ t, test l t=true := by
  simp only [fallback,Chart.exact_negative]

theorem canonical (l : List Bool) : test l (Chart.make (shrink l))=true ↔ ¬Occurs l := by
  rw [fallback,Chart.deterministic]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache.fallback
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache.external_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache.external_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache.reject
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache.complete
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache.canonical
