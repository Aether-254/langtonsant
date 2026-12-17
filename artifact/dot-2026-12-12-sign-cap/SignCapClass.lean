import SignCapStock

/-!
# Fixed-period obstruction, before the period-104 import

The period classification is needed only on the finite replacement
or finite core. There is no finiteness hypothesis on the source.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Capped

open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active
open Bilateral.Active.Focus Bilateral.Active.Compact Rigid

def Classifies : Prop :=
  ∀ z : State, FiniteSupport z.board → (∃ T v, HighwayFrom z T 104 v) →
    EventuallyStandard z

variable {s z : State} {k : Nat}

theorem Classifies.patch (h : Classifies) (hs : Stable s 104) (c : Patch s k) :
    EventuallyStandard c.core :=
  h c.core c.finite (core_period c hs)

theorem Classifies.every (h : Classifies) (hs : Stable s 104) (c : Patch s k) :
    Saturated c.core ∧ ∃ B, ∀ n, B≤n → c.sel n →
      Path (snap s n) c.core ∧ Stock (snap s n) c.marks ∧ ∀ p, c.extra n p=false :=
  exact_stock c (h.patch hs c) (finite.mp hs 4)

theorem Classifies.trigger (h : Classifies) (hs : Stable s 104)
    (hm : Often (fun r => Cap r k) s) : EventuallyStandard s := by
  obtain ⟨c⟩ := Compact.patch hm
  exact transfer c (h.patch hs c) (finite.mp hs 4)

theorem Classifies.cap_iff (h : Classifies) :
    EventuallyStandard s ↔ Stable s 104 ∧ ∃ k, Often (fun r => Cap r k) s := by
  refine ⟨fun hh => ⟨settle hh,23,standard_often hh⟩,?_⟩
  rintro ⟨hs,k,hm⟩
  exact h.trigger hs hm

theorem Classifies.growth (h : Classifies) (hs : Stable s 104)
    (hn : ¬EventuallyStandard s) (k : Nat) :
    ∃ B, ∀ n, B≤n → ¬Cap (run s n) k := by
  apply Classical.byContradiction
  intro he
  apply hn
  apply h.trigger (k:=k) hs
  intro B
  apply Classical.byContradiction
  intro hu
  exact he ⟨B,fun n hB hc => hu ⟨n,hB,hc⟩⟩

theorem Classifies.limit (h : Classifies) (hs : Stable s 104)
    (hz : Cluster s z) (hf : Supply z) : EventuallyStandard z := by
  obtain ⟨xs,hx⟩ := hf
  have hv : Cluster s (replace z xs) := by
    intro N B
    obtain ⟨t,ht,_,he⟩ := hz N B
    exact ⟨t,ht,trivial,fun i hi => (he i hi).trans (hx.path.read i)⟩
  exact hx.path.eventual.mpr (h _ hx.finite (hv.translation hs (Grid.active hx.finite)))

theorem Classifies.supplied (h : Classifies) (hs : Stable s 104)
    (hz : Cluster s z) (hf : Supply z) : EventuallyStandard s :=
  Rigid.lift hs hz (h.limit hs hz hf)

theorem Classifies.limit_iff (h : Classifies) :
    EventuallyStandard s ↔ Stable s 104 ∧ ∃ z, Cluster s z ∧ Supply z := by
  refine ⟨fun hh => ⟨settle hh,_,canonical hh,Supply.of_finite highwaySeed_finite⟩,?_⟩
  rintro ⟨hs,z,hz,hf⟩
  exact h.supplied hs hz hf

end LangtonsAnt.SignTrace.Grid.Local.Limit.Capped
