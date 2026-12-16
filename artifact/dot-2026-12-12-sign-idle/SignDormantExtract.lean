import SignDormantClock

/-!
# Classification of the zero-contact case

On an unrestricted board the untouched condition is equivalent
to the same normalized read word as blank. For finite inputs
the entire family of successful extraction proposals is explicit.
-/

namespace LangtonsAnt.SignTrace.Dormant
open Signature (Certified Profile extract)
open Oblique.Clock (times)

variable {f : FiniteState} {r : Profile} {T Q : Nat} {w : Point} {d : Int}

theorem none_iff (hr : Certified f r) :
    r.L=0 ↔ readColor f.toState=readColor blank :=
  (Onset.absent hr.clock).trans (blank_iff _)

theorem extract_preset :
    extract f T Q w=some (preset f.dir) ↔
      readColor f.toState=readColor blank ∧ 9977≤T ∧
        ∃ k : Nat, 0<k ∧ Q=104*k ∧ w=times (rotatePoint f.dir (-2,-2)) k := by
  rw [Signature.extract_iff,preset_iff]
  constructor
  · rintro ⟨hq,hh,he⟩
    have hm := motion ((blank_iff _).mpr he)
    exact ⟨he,(hm.translation_iff.mp hh).resolve_left (fun h => by omega)⟩
  rintro ⟨he,ht,k,hk,hq,hw⟩
  have hm := motion ((blank_iff _).mpr he)
  exact ⟨by omega,hm.translation_iff.mpr (Or.inr ⟨ht,k,hk,hq,hw⟩),he⟩

theorem affine_iff (h : Untouched f.toState) :
    Affine f.toState T Q d ↔ (Q=0 ∧ d=0) ∨
      9977≤T ∧ ∃ k : Nat, 0<k ∧ Q=104*k ∧ d=(k:Int)*12 :=
  Signature.affine ((preset_iff _).mpr ((blank_iff _).mp h))

theorem blank_law (T Q : Nat) (d : Int) :
    Affine blank T Q d ↔ (Q=0 ∧ d=0) ∨
      9977≤T ∧ ∃ k : Nat, 0<k ∧ Q=104*k ∧ d=(k:Int)*12 :=
  affine_iff (f:=finiteBlank) (fun _ => rfl)

theorem blank_result (T Q : Nat) :
    AffineCheck.solve finiteBlank T Q=Signature.stepAt (preset .north) T Q := by
  have hc : Certified finiteBlank (preset .north) := ⟨clocks (fun _ => rfl),step (fun _ => rfl)⟩
  have hh (d : Int) := (AffineCheck.solve_iff (f:=finiteBlank) (T:=T) (P:=Q) (d:=d)).trans
    (Signature.stepAt_iff hc).symm
  cases he : AffineCheck.solve finiteBlank T Q with
  | some d => exact ((hh d).mp he).symm
  | none =>
    cases hc : Signature.stepAt (preset .north) T Q with
    | none => rfl
    | some d => rw [(hh d).mpr hc] at he;contradiction

end LangtonsAnt.SignTrace.Dormant
