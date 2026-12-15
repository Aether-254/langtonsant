import RecentExit
import LedgerBook

/-!
# A recent-cell application with the two kinds of misses separated

Distant query counts test membership before the query, regardless
of color. BlackCountBound.missCount only counts black such queries.
The release event bounds below require the displayed restriction
on the actual number of distinct sites in the window.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Recent
open BlackCountBound
open Mouth.Pocket.Ten (rangeSize)

variable {s : State} {W T n q a m j : Nat}

theorem long_gaps (s : State) (T n : Nat) (hW : W≤18)
    (hr : q*width W≤a*gain W) :
    q*n ≤ a*(distant s W T n).length+offset W q a := by
  rw [←count]
  exact (TraceBook.Ledger.demand_iff hW hr).mpr (Nat.le_refl _) _ _ _
    (capacity s W T n) (demand s W T n)

theorem eighteen (s : State) (T n : Nat) :
    n ≤ 56*(distant s 18 T n).length+55 := by
  have h := long_gaps s T n (Nat.le_refl 18) (by decide : 1*width 18≤56*gain 18)
  change 1*n≤56*(distant s 18 T n).length+55 at h
  rwa [Nat.one_mul] at h

theorem eleven (s : State) (T n : Nat) :
    7*n ≤ 48*(distant s 11 T n).length+189 :=
  long_gaps s T n (by decide : 11≤18) (by decide : 7*width 11≤48*gain 11)

theorem endpoint_cost (hW : 0<W) (hm : m≤18)
    (hn : chart m j<n) (ha : rangeSize (run s T) n≤m) :
    (j:Int)<black s W T n ∧ (j:Int)<terminal s W T n :=
  joint checked hW hm hn ha

theorem restricted (hW : 0<W) (hn : 53≤n) (ha : rangeSize (run s T) n≤18) :
    7-(W:Int)≤missCount s W T n ∧ 7-(W:Int)≤evictionCount s W T n :=
  events (m:=18) (j:=6) checked hW (Nat.le_refl 18) (show chart 18 6<n from hn) ha

theorem four (hn : 53≤n) (ha : rangeSize (run s T) n≤18) :
    3≤missCount s 4 T n ∧ 3≤evictionCount s 4 T n :=
  restricted (by decide) hn ha

end LangtonsAnt.RangePower.Root.TraceBook.Recent
