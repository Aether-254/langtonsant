import LedgerLong
import TraceBook

/-!
# Adaptive replacement with and without prefetches

A is an arbitrary sequence of lists fixed even with access to
the whole trajectory. A 0 costs nothing. At time i the miss test
uses A i before allowing the current site to enter. Besides misses,
the full charge bills distinct imported sites from outside
A i ∪ {current query} when forming A (i+1), only if i+1<n.
No contents after the final query matter. Both colors count.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Ledger
open Mouth.Pocket.Ten (rangeSize)
noncomputable section

variable {s : State} {A : Plan} {m n q a K : Nat}

theorem prefetch_iff (hm : m≤18) (hr : q*width m≤a*gain m) :
    (∀ t B l, Fits B m l →
      q*l≤a*(failures t B l+importsPaid t B l)+K) ↔ offset m q a≤K :=
  (sharp checked trials corners hm hr).1

theorem demand_iff (hm : m≤18) (hr : q*width m≤a*gain m) :
    (∀ t B l, Fits B m l → Demand t B l →
      q*l≤a*failures t B l+K) ↔ offset m q a≤K :=
  (sharp checked trials corners hm hr).2.1

theorem finite_iff (hm : m≤18) (hr : q*width m≤a*gain m) :
    Tiny m q a K ↔ offset m q a≤K :=
  (sharp checked trials corners hm hr).2.2

theorem eleven (ha : Fits A 11 n) (hd : Demand s A n) :
    7*n≤48*failures s A n+189 :=
  (demand_iff (m:=11) (q:=7) (a:=48) (K:=189) (by decide) (by decide)).mpr
    (by decide) s A n ha hd

theorem eighteen (ha : Fits A 18 n) (s : State) :
    n≤56*(failures s A n+importsPaid s A n)+55 := by
  have h := (prefetch_iff (m:=18) (q:=1) (a:=56) (K:=55)
    (by decide) (by decide)).mpr (by decide) s A n ha
  rwa [Nat.one_mul] at h

theorem color_price (hm : m≤18) (ha : rangeSize s n≤m)
    (A : Plan) (b : Bool) : n≤chart m (budget s A b n) :=
  clock checked hm ha A b

theorem colors_eighteen (ha : rangeSize s 55≤18) (A : Plan) (b : Bool) :
    7≤(painted s b (A 0)).length + colored s A b 55 := by
  rw [show 55=cap 18 by decide] at ha ⊢
  exact maximal_cost checked (Nat.le_refl 18) ha A b

end
end LangtonsAnt.RangePower.Root.TraceBook.Ledger
