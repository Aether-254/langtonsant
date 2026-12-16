import SignCheckRays

/-!
# A finite geometric guard at a proposed alignment time

The only candidate drift is the displacement from U to U+P.
An existing exact verifier handles translation; a second check
removes the rays touching any initially black site.
-/

namespace LangtonsAnt.SignTrace.AffineCheck

def shift (f : FiniteState) (U P : Nat) : Point :=
  subPoint (f.run (U+P)).pos (f.run U).pos

def geometry (f : FiniteState) (U P : Nat) : Bool :=
  let v := shift f U P
  Oblique.Footprint.check f U P v && clear f U P v

variable {f : FiniteState} {U P : Nat} {v : Point}

theorem only (h : HighwayFrom f.toState U P v) : shift f U P=v := by
  rw [shift,←position,←position,(h U (Nat.le_refl _)).1]
  exact subPoint_addPoint _ _

theorem geometry_iff (hp : 0<P) :
    geometry f U P=true ↔ Away f U ∧ ∃ v, HighwayFrom f.toState U P v := by
  simp only [geometry,Bool.and_eq_true,Oblique.Footprint.check_iff hp]
  constructor
  · rintro ⟨h,hc⟩
    exact ⟨(clear_iff hp h).mp hc,_,h⟩
  rintro ⟨ha,v,hv⟩
  rw [only hv]
  exact ⟨hv,(clear_iff hp hv).mpr ha⟩

end LangtonsAnt.SignTrace.AffineCheck
