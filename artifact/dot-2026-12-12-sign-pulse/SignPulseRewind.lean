import SignPulseTime

/-!
# Pull the profile back to the earliest physical entrance

The canonical phase may begin strictly after physical translation.
The measured deadline law holds even between these two times.
-/

namespace LangtonsAnt.SignTrace.Pulse
open Delta (EndAt atSite)
open Signature (Profile Certified)
open Shifts (relative)

def phase (U t : Nat) := (t+(104-U%104))%104

variable {s : State} {f : FiniteState} {r : Profile} {w v : Point} {U t P L : Nat}

theorem shift_ink (h : HighwayFrom s t P w) (j : Nat) :
    atSite s t (t+j)=atSite s (t+P) (t+P+j) := by
  have hh := Shifts.reuse h (Nat.le_refl _)
  have hc := congrFun hh.1 j
  have hs := congrFun hh.2 j
  rw [signal,signal,hc] at hs
  rw [atSite,atSite,run_add s t j,run_add s (t+P) j]
  cases he : readColor (run s (t+P)) j <;> simp [he] at hs <;> exact hs

theorem previous (h : HighwayFrom s t P w)
    (he : EndAt s (t+P) (t+P+L)) : EndAt s t (t+L) := by
  refine ⟨by omega,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj⟩ := Nat.le.dest (show t≤i by omega)
    rw [←hj,shift_ink h]
    exact he.clear _ (by omega)
  intro hl
  rw [show t+L-1=t+(L-1) by omega,shift_ink h,show t+P+(L-1)=t+P+L-1 by omega]
  exact he.last (by omega)

theorem rewind (hs : StandardHighwayFrom s U v) (h : HighwayFrom s t P w) (hp : 0<P) :
    EndAt s t (t+lag (phase U t)) := by
  have ht := Oblique.Clock.repeat_shift (Oblique.Clock.pull h hp hs.1) U
  apply previous ht
  have he := time hs (t+104*U-U)
  rw [show U+(t+104*U-U)=t+104*U by omega] at he
  have hh : lag (t+104*U-U)=lag (phase U t) := by
    unfold lag phase
    rw [show (t+104*U-U)%104=(t+(104-U%104))%104 by omega,Nat.mod_mod]
  rwa [hh] at he

theorem entire (hr : Certified f r) (hs : StandardHighwayFrom f.toState U v) (ht : r.u≤t) :
    (relative f r t).a=lag (phase U t) ∧ (relative f r t).L=lag (phase U t) := by
  have h : HighwayFrom f.toState t r.p r.v :=
    fun i hi => hr.clock.motion.shift i (by omega)
  have he := Delta.unique (Delta.align hr t) (rewind hs h hr.clock.motion.pos)
  rw [Delta.deadline] at he
  have hh := (Shifts.translated hr ht).2.1
  omega

end LangtonsAnt.SignTrace.Pulse
