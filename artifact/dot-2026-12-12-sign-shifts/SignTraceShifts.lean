import SignShiftRows

/-!
# All shifted reset clocks from one checked translation witness

The resulting finite tables answer arbitrary shift times t. In
the affine question the reference at t is (f.run t).toState.board.
-/

namespace LangtonsAnt.SignTrace.Shifts
open Signature (Profile Certified extract shiftAt stepAt)

variable {f : FiniteState} {r z : Profile} {t a b U P : Nat} {v : Point}

theorem run_iff (hr : Certified f r) (ha : a∈earlier f r) (hb : b<r.u) :
    (∀ i, a≤i → i≤b → i∈earlier f r) ↔
      ∀ i, a≤i → i<b → event f r i=false := by
  constructor
  · intro hh i hi hj
    exact (persists hr (t:=i) (by omega) (hh _ hi (by omega))).mp (hh _ (by omega) (by omega))
  intro he i hi hj
  induction hi with
  | refl => exact ha
  | @step j hj' ih =>
    exact (persists hr (t:=j) (by omega) (ih (by omega))).mpr (he j hj' (by omega))

theorem strict_fold (hr : Certified f r) :
    (transientRows f r)[t]?=some .lt ↔
      t<r.u ∧ load f r t=[] ∧ predecessor f r∈(f.run t).black := by
  rw [earlier_row,cancel_iff hr]

theorem fold (hr : Certified f r) :
    ((transientRows f r)[t]?=some .lt ↔ (relative f r t).a<(relative f r t).u) ∧
    ((transientRows f r)[t]?=some .eq ↔ (relative f r t).a=(relative f r t).u) ∧
    ((transientRows f r)[t]?.getD .gt=.gt ↔ (relative f r t).u<(relative f r t).a) := by
  refine ⟨earlier_row.trans (earlier_iff hr),same_row.trans (same_iff hr),?_⟩
  rw [row_eq]
  by_cases ht : t<r.u
  · rw [ite_eq_left ht]
    exact (exact hr t).2.2
  rw [ite_eq_right ht]
  obtain ⟨hu,_,ha⟩ := translated hr (t:=t) (by omega)
  exact ⟨fun _ => by omega,fun _ => rfl⟩

theorem accessible (h : extract f U P v=some r) (t : Nat) :
    ∃ z, lookup r (atlas f r) t=some z ∧
      Certified (f.run t) z ∧ z.u=r.u-t ∧ z.p=r.p ∧ z.v=r.v ∧ z.d=r.d := by
  have hr := (Signature.extract_iff.mp h).2.2
  exact ⟨_,row hr t,reset hr t,rfl,rfl,rfl,rfl⟩

theorem answers (h : extract f U P v=some r) (hz : lookup r (atlas f r) t=some z)
    (T Q : Nat) :
    (∀ w, shiftAt z T Q=some w ↔ HighwayFrom f.toState (t+T) Q w) ∧
    (∀ d, stepAt z T Q=some d ↔ Affine (f.run t).toState T Q d) := by
  have hc := (lookup_iff (Signature.extract_iff.mp h).2.2).mp hz
  exact ⟨fun _ => (Signature.shiftAt_iff hc).trans (law _ _ _ _ _),
    fun _ => Signature.stepAt_iff hc⟩

end LangtonsAnt.SignTrace.Shifts
