import SignShiftMotion

/-!
# A finite record of overlap with the final physical tail

Keep only the sites black at t which the original trajectory
queries at least once from u onward. In the transient, all of
these queries are future ones. The list predicate is valid with
repeated entries in the finite board representation.
-/

namespace LangtonsAnt.SignTrace.Shifts
open Signature (Profile Certified)

def visits (f : FiniteState) (r : Profile) :=
  Oblique.Footprint.touches (f.run r.u) r.p r.v

def load (f : FiniteState) (r : Profile) (t : Nat) :=
  (f.run t).black.filter (visits f r)

def predecessor (f : FiniteState) (r : Profile) := (f.run (r.u-1)).pos

variable {f : FiniteState} {r : Profile} {q : Point} {t B : Nat}

theorem visits_iff (hr : Certified f r) :
    visits f r q=true ↔ ∃ i, r.u≤i ∧ (f.run i).pos=q := by
  simp only [visits,AffineCheck.touches_exact hr.clock.motion.pos hr.clock.motion.shift,
    AffineCheck.position]

theorem member (hr : Certified f r) (t : Nat) :
    q∈load f r t ↔ q∈(f.run t).black ∧ ∃ i, r.u≤i ∧ (f.run i).pos=q := by
  rw [load,List.mem_filter,visits_iff hr]

theorem empty (hr : Certified f r) (t : Nat) :
    load f r t=[] ↔ ∀ i, r.u≤i → (f.run i).pos∉(f.run t).black := by
  constructor
  · intro hh i hi hm
    have he := (member hr t).mpr ⟨hm,i,hi,rfl⟩
    rw [hh] at he
    contradiction
  intro hh
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hm,i,hi,he⟩ := (member hr t).mp hq
  exact hh i hi (he.symm ▸ hm)

theorem bound (hr : Certified f r) (t B : Nat) :
    (relative f r t).L≤B ↔ ∀ i, t+B≤i → (f.run i).pos∉(f.run t).black := by
  have hm := motion hr t
  change Signature.cutoff (f.run t) _ _ _≤B ↔ _
  rw [Signature.cutoff_le hm.shift hm.pos]
  constructor
  · intro hh i hi
    obtain ⟨j,hj⟩ := Nat.le.dest (show t≤i by omega)
    intro he
    have h := hh j (by rw [concatenate,hj];exact he)
    omega
  intro hh j he
  rw [concatenate] at he
  exact Nat.lt_of_not_le (fun h => hh (t+j) (by omega) he)

theorem empty_iff (hr : Certified f r) (ht : t≤r.u) :
    load f r t=[] ↔ (relative f r t).L≤r.u-t := by
  rw [empty hr,bound hr,show t+(r.u-t)=r.u by omega]

theorem equal_iff (hr : Certified f r) (ht : t<r.u) :
    (relative f r t).L=r.u-t ↔ load f r t=[] ∧ predecessor f r∈(f.run t).black := by
  have he := empty_iff hr (t:=t) (by omega)
  have hb := bound hr t (r.u-1-t)
  rw [show t+(r.u-1-t)=r.u-1 by omega] at hb
  unfold predecessor
  constructor
  · intro hh
    refine ⟨he.mpr (by omega),?_⟩
    apply Classical.byContradiction
    intro hm
    have hz := (empty hr t).mp (he.mpr (by omega))
    have hh' := hb.mpr fun j hj => by
      by_cases hj' : j=r.u-1
      · exact hj'.symm ▸ hm
      exact hz j (by omega)
    omega
  rintro ⟨hh,hm⟩
  have := he.mp hh
  have hn : ¬ (relative f r t).L≤r.u-1-t := fun h => hb.mp h _ (Nat.le_refl _) hm
  omega

end LangtonsAnt.SignTrace.Shifts
