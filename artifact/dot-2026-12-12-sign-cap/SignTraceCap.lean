import SignCapClass
import SignGrid104

/-!
# A fixed cap or a finite-active read limit under Stable 104

The verified period classifier is invoked on finite boards only.
All conclusions allow arbitrary initial coloring of the source.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Capped

open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active
open Bilateral.Active.Focus Bilateral.Active.Compact

variable {s z : State} {k : Nat}

theorem certified : Classifies := fun _ hf => (Classified.period hf).mpr

theorem realize (hs : Stable s 104) (c : Patch s k) :
    Saturated c.core ∧ ∃ B, ∀ n, B≤n → c.sel n →
      Path (snap s n) c.core ∧ Stock (snap s n) c.marks ∧ ∀ p, c.extra n p=false :=
  certified.every hs c

theorem capped_criterion :
    EventuallyStandard s ↔ Stable s 104 ∧ ∃ k, Often (fun r => Cap r k) s :=
  certified.cap_iff

theorem capped_23 :
    EventuallyStandard s ↔ Stable s 104 ∧ Often (fun r => Cap r 23) s :=
  ⟨fun h => ⟨Rigid.settle h,standard_often h⟩,
    fun ⟨hs,hm⟩ => certified.trigger hs hm⟩

theorem supplied_criterion :
    EventuallyStandard s ↔ Stable s 104 ∧ ∃ z, Cluster s z ∧ Supply z :=
  certified.limit_iff

theorem growth (hs : Stable s 104) (hn : ¬EventuallyStandard s) (k : Nat) :
    ∃ B, ∀ n, B≤n → ¬Cap (run s n) k :=
  certified.growth hs hn k

theorem infinite (hs : Stable s 104) (hn : ¬EventuallyStandard s)
    (hz : Cluster s z) : ¬Supply z := fun hf => hn (certified.supplied hs hz hf)

/- Audit in this entry point so the classifier is imported only once. -/
example (hs : Stable s 104) (hm : Often (fun r => Cap r k) s) :
    EventuallyStandard s := capped_criterion.mpr ⟨hs,k,hm⟩

#print axioms lock
#print axioms beyond
#print axioms recover
#print axioms Locked.standard
#print axioms transfer
#print axioms Locked.stock
#print axioms Locked.empty
#print axioms Locked.saturated
#print axioms exact_stock
#print axioms cap_at_seed
#print axioms standard_often
#print axioms Classifies.patch
#print axioms Classifies.every
#print axioms Classifies.trigger
#print axioms Classifies.cap_iff
#print axioms Classifies.growth
#print axioms Classifies.limit
#print axioms Classifies.supplied
#print axioms Classifies.limit_iff
#print axioms certified
#print axioms realize
#print axioms capped_criterion
#print axioms capped_23
#print axioms supplied_criterion
#print axioms growth
#print axioms infinite

end LangtonsAnt.SignTrace.Grid.Local.Limit.Capped
