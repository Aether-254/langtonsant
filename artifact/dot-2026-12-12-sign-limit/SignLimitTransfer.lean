import SignLimitRead

/-!
# Full metric periodicity at an actual read limit

The original orbit has a separate starting time for each horizon.
For a limit the equalities all begin at zero. Neither this step nor
its hypotheses imply physical periodicity for an infinite-supply limit.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit
open Bilateral Bilateral.Active Bilateral.Active.Focus Bilateral.Active.Compact

variable {s z : State} {P T N d n t a k : Nat} {S : Nat → Prop}

theorem Along.transfer (hz : Along s S z) (hs : Stable s P) :
    Equal z z 0 (0+P) := by
  apply triangular.mpr
  intro a d
  obtain ⟨T,hT⟩ := finite.mp hs d
  obtain ⟨t,ht,_,hh⟩ := hz (P+a+d) T
  have hx := hT (t+a) (by omega)
  rw [show t+a+P=t+(P+a) by omega] at hx
  rw [Nat.zero_add,Nat.zero_add]
  exact (observe hh (show a+d≤P+a+d by omega)).symm.trans
    (hx.trans (observe hh (Nat.le_refl _)))

theorem Along.translation (hz : Along s S z) (hs : Stable s P)
    (hf : Delta.ActiveFinite z) : ∃ U v, HighwayFrom z U P v :=
  (criterion hf).mp ⟨_,next (hz.transfer hs)⟩

theorem selected (c : Patch s k) : Along s c.sel c.core := by
  intro N B
  obtain ⟨V,hv⟩ := c.continuity N
  obtain ⟨t,ht,hh⟩ := c.often (max V B)
  exact ⟨_,by omega,hh,hv _ (by omega) hh⟩

theorem core_metric (c : Patch s k) (hs : Stable s P) : Equal c.core c.core 0 (0+P) :=
  (selected c).transfer hs

theorem core_period (c : Patch s k) (hs : Stable s P) :
    ∃ U v, HighwayFrom c.core U P v :=
  (reset_period c.finite P).mp ⟨_,core_metric c hs⟩

theorem smaller (hs : Stable s P) (hm : ¬Moves s)
    (hk : Often (fun r => Cap r k) s) :
    ∃ c : Patch s k, c.marks.length<k ∧ Equal c.core c.core 0 (0+P) ∧
      ∃ U v, HighwayFrom c.core U P v := by
  obtain ⟨c⟩ := patch hk
  exact ⟨c,c.drop hm,core_metric c hs,core_period c hs⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit
