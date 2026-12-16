import SignPulseGuide

/-!
# The reset delay function on every standard suffix

No finite-support hypothesis is needed to transfer the
two-time board readings from the standard physical seed.
-/

namespace LangtonsAnt.SignTrace.Pulse
open Delta (EndAt atSite)
open Signature (Profile Certified)
open Shifts (relative)

def lag (i : Nat) : Nat := cut (i%104) - i%104

variable {s : State} {f : FiniteState} {r : Profile} {v : Point} {U a i : Nat}

theorem shifted (h : ∀ j, readColor s (a+j)=standardColor j) (t j : Nat) :
    atSite s (a+t) (a+j)=atSite LangtonsAnt.Onset.guide t j := by
  have hh (n : Nat) : readColor (run s a) n=standardColor n := by
    rw [←h,readColor,readColor,run_add]
  rw [atSite,run_add,run_add]
  exact transfer hh t j

theorem block (h : ∀ j, readColor s (a+j)=standardColor j) (hi : i<104) :
    EndAt s (a+i) (a+cut i) := by
  have he := guide_end hi
  have hl := (chart hi).1
  refine ⟨by omega,?_,?_⟩
  · intro j hj
    obtain ⟨k,hh⟩ := Nat.le.dest (show a≤j by omega)
    rw [←hh,shifted h]
    exact he.clear _ (by omega)
  intro _
  rw [show a+cut i-1=a+(cut i-1) by omega,shifted h]
  exact he.last (by omega)

theorem time (h : StandardHighwayFrom s U v) (n : Nat) :
    EndAt s (U+n) (U+n+lag n) := by
  let a := U+(n-n%104)
  have hh (j : Nat) : readColor s (a+j)=standardColor j := by
    rw [show a+j=U+(n-n%104+j) by unfold a;omega,h.2]
    unfold standardColor
    rw [show (n-n%104+j)%104=j%104 by omega]
  have hi : n%104<104 := by omega
  have hl := (chart hi).1
  have he := block hh hi
  rw [show a+n%104=U+n by unfold a;omega,
    show a+cut (n%104)=U+n+lag n by unfold a lag;omega] at he
  exact he

theorem at_shift (hr : Certified f r) (h : StandardHighwayFrom f.toState U v) (n : Nat) :
    (relative f r (U+n)).a=lag n ∧ (relative f r (U+n)).L=lag n := by
  have hu := hr.clock.motion.entry _ _ _ (by decide) h.1
  have hh := (Shifts.translated hr (show r.u≤U+n by omega)).2.1
  have he := Delta.unique (Delta.align hr (U+n)) (time h n)
  rw [Delta.deadline] at he
  omega

end LangtonsAnt.SignTrace.Pulse
