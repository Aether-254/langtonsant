import SignLimitOrbit

/-!
# The entire spectrum of stable periods from one limit

Once a positive stable period exists, one chosen read limit tests
every other candidate Q, including Q=0. Its metric comparisons
are at zero, not just eventually. The physical statement requires
finite active supply only for the chosen limit.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit
open Bilateral Bilateral.Active Bilateral.Active.Focus Bilateral.Active.Compact

variable {s z : State} {P T N d n t a k : Nat} {S : Nat → Prop}

theorem spectrum (hs : Stable s P) (hp : 0<P) (hz : Cluster s z) (Q : Nat) :
    Stable s Q ↔ Equal z z 0 (0+Q) := by
  refine ⟨fun h => all.mp h z hz,?_⟩
  intro h
  apply all.mpr
  intro u hu
  obtain ⟨a,_,he⟩ := orbit hs hp hz hu
  intro i d
  have hh := h (a+i) d
  rw [Nat.zero_add,show 0+Q+(a+i)=a+(0+Q+i) by omega] at hh
  exact (he i d).trans (hh.trans (by simpa using (he (0+Q+i) d).symm))

theorem physical_spectrum (hs : Stable s P) (hp : 0<P) (hz : Cluster s z)
    (hf : Delta.ActiveFinite z) (Q : Nat) :
    Stable s Q ↔ ∃ U v, HighwayFrom z U Q v := by
  rw [spectrum hs hp hz]
  constructor
  · exact fun he => (criterion hf).mp ⟨_,next he⟩
  rintro ⟨U,v,hu⟩
  exact pull (from_full (physical hu)) hp (all.mp hs _ hz)

theorem patch_spectrum (hs : Stable s P) (hp : 0<P) (c : Patch s k) (Q : Nat) :
    Stable s Q ↔ ∃ U v, HighwayFrom c.core U Q v :=
  physical_spectrum hs hp (selected c).cluster (Grid.active c.finite) Q

theorem tail (hs : Stable s P) (hp : 0<P) (hz : Cluster s z)
    (hf : Delta.ActiveFinite z) :
    ∃ U v r, HighwayFrom z U P v ∧ r<P ∧
      ∀ n B, ∃ t, B≤t ∧ t%P=r ∧ Strip s z t U n := by
  obtain ⟨U,v,hu⟩ := Along.translation hz hs hf
  obtain ⟨r,hr⟩ := label hp hz
  refine ⟨U,v,(r+U)%P,hu,Nat.mod_lt _ hp,?_⟩
  intro n B
  obtain ⟨V,hv⟩ := hr.track hs n
  obtain ⟨t,ht,he⟩ := point (Nat.mod_lt (r+U) hp) (max V B)
  exact ⟨_,by omega,he,hv _ _ (by omega) he⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit
