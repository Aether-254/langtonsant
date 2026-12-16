import SignShiftAtlas

/-!
# Updating the finite tail projection

A single query changes one bit. The active projection therefore
has a one-site update, without periodic re-filtering of the
whole board. A shift can stay in the positive cancellation class
for one more step exactly when that update is invisible both to
the final footprint and to the pre-entrance site.
-/

namespace LangtonsAnt.SignTrace.Shifts
open Signature (Profile Certified)

def event (f : FiniteState) (r : Profile) (t : Nat) :=
  visits f r (f.run t).pos || decide ((f.run t).pos=predecessor f r)

variable {f : FiniteState} {r : Profile} {t : Nat} {q : Point}

theorem toggle_filter (A : Point → Bool) (X : List Point) (q : Point) :
    (toggleCells X q).filter A =
      if A q then toggleCells (X.filter A) q else X.filter A := by
  by_cases hx : q∈X
  · rw [toggleCells,ite_eq_left hx]
    by_cases hq : A q=true
    · rw [ite_eq_left hq,toggleCells,ite_eq_left (List.mem_filter.mpr ⟨hx,hq⟩)]
      simp only [List.filter_filter]
      congr 1
      funext p
      exact Bool.and_comm _ _
    rw [ite_eq_right hq,List.filter_filter]
    have he : (fun p => A p && p != q)=A := by
      funext p
      by_cases hp : p=q
      · subst p
        simp [Bool.eq_false_iff.mpr hq]
      simp [hp]
    rw [he]
  have hp : q∉X.filter A := fun h => hx (List.mem_filter.mp h).1
  simp [toggleCells,hx,hp,List.filter_cons]

theorem load_step (f : FiniteState) (r : Profile) (t : Nat) :
    load f r (t+1)=if visits f r (f.run t).pos then
      toggleCells (load f r t) (f.run t).pos else load f r t :=
  toggle_filter (visits f r) (f.run t).black (f.run t).pos

theorem flips (f : FiniteState) (t : Nat) (q : Point) :
    q∈(f.run (t+1)).black ↔
      if q=(f.run t).pos then q∉(f.run t).black else q∈(f.run t).black := by
  change q∈toggleCells (f.run t).black (f.run t).pos ↔ _
  by_cases hb : (f.run t).pos∈(f.run t).black <;>
    by_cases hp : q=(f.run t).pos <;> simp [toggleCells,hb,hp]

theorem persists (hr : Certified f r) (ht : t+1<r.u) (hc : t∈earlier f r) :
    t+1∈earlier f r ↔ event f r t=false := by
  obtain ⟨_,he,hp⟩ := (cancel_iff hr).mp hc
  rw [cancel_iff hr,and_iff_right ht,load_step,he,flips,event]
  by_cases hv : visits f r (f.run t).pos=true
  · simp [hv,toggleCells]
  by_cases hq : predecessor f r=(f.run t).pos
  · rw [ite_eq_left hq]
    rw [hq] at hp
    simp [hp,hq,hv]
  simp [hv,hq,Ne.symm hq,hp]

end LangtonsAnt.SignTrace.Shifts
