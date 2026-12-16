import CacheRows

/-!
# Only positive verified breaks reach transcript geometry
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache

open Punch.Bright Chart
attribute [local irreducible] Local

/-- Second pass, called only after all local comparisons succeed.
    With no positive return claim no stamp is requested. -/
def passes (m : List Bool) (f : Nat → Option Nat) (t : Table) (z : Nat) :=
  let k := Chart.cost f (R t) z
  if k=0 then true else !(Weave.emit m k (Weave.chain f k z))

def sweep (m : List Bool) (f : Nat → Option Nat) (t : Table) :=
  if rows (card m) f t then (List.range (card m)).all (passes m f t) else false

variable {l : List Bool} {t : Table} {z : Nat}

theorem passes_iff (ht : rows (card (shrink l)) (advance (shrink l)) t=true) :
    passes (shrink l) (advance (shrink l)) t z=true ↔
      ∀ k, Claim (advance (shrink l)) (R t) z k → ¬Stamp (shrink l) z k := by
  let k := Chart.cost (advance (shrink l)) (R t) z
  by_cases hk : k=0
  · refine ⟨fun _ j hj => ?_,fun _ => ?_⟩
    · obtain ⟨hp,he⟩ := Chart.cost_iff.mp hj
      change k=j at he
      omega
    simp [passes,show Chart.cost (advance (shrink l)) (R t) z=0 from hk]
  have hp : 0<k := Nat.pos_of_ne_zero hk
  have hc := (safe (closed (shrink l)) ht hp).2.2
  change (if k=0 then true else !(Weave.emit _ k (Weave.chain _ k z)))=true ↔ _
  rw [ite_eq_right hk,Bool.not_eq_true',←Bool.not_eq_true,Weave.terminal hc rfl]
  constructor
  · intro hn j hj
    have he : k=j := (Chart.cost_iff.mp hj).2
    rwa [←he]
  exact fun h => h k (Chart.paid hp)

theorem sweep_eq (l : List Bool) (t : Table) :
    sweep (shrink l) (advance (shrink l)) t=Chart.verify (shrink l) t := by
  apply Bool.eq_iff_iff.mpr
  rw [sweep,Chart.verify_iff]
  split
  · next ht =>
    obtain ⟨hs,hb,hg⟩ := (rows_iff (closed (shrink l))).mp ht
    simp only [List.all_eq_true,List.mem_range,passes_iff ht]
    refine ⟨fun h => ⟨hs,hb,hg,fun z k hc => ?_⟩,
      fun h z _ => h.2.2.2 z⟩
    exact h z (checked_break (closed (shrink l)) ht hc).1 k hc
  next ht =>
    constructor
    · intro h;contradiction
    rintro ⟨hs,hb,hg,_⟩
    exact (ht ((rows_iff (closed (shrink l))).mpr ⟨hs,hb,hg⟩)).elim

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache.passes_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache.sweep_eq
