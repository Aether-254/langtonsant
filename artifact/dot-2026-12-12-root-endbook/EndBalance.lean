import EndGrowth

/-!
# Duration against net ink variation

If the net number of right minus left turns has magnitude G, then
at one endpoint one color occupies at most floor((m-G)/2) slots
of a duplicate-free m-site cover. Apply the same discovery chart
at that endpoint. At a maximum-duration window the absolute net
turn-balance never exceeds three, including the 55-query endpoint.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Endpoints
open Picket.Time (Covers seen_cover)
open Mouth.Pocket.Ten (rangeSize trace)
open Mouth.Pocket.Ten.Track (seen_nodup)

variable {s : State} {m n : Nat} {A : List Point}

theorem imbalance (hc : Verified) (hm : m≤18)
    (ha : A.length≤m) (hd : A.Nodup) (h : Covers s n A) :
    n≤chart m ((m-(wordGrowthInt n (readColor s)).natAbs)/2) := by
  let u := run s n
  let M := (m-(wordGrowthInt n (readColor s)).natAbs)/2
  have hx := partition s A
  have hy := partition u A
  have hz := growth h hd
  have choice :
      (panel s A true).length≤M ∨ (panel s A false).length≤M ∨
      (panel u A true).length≤M ∨ (panel u A false).length≤M := by
    unfold M u at *
    omega
  rcases choice with he|he|he|he
  · exact Nat.le_trans (start hc hm ha h true) (cols hm he)
  · exact Nat.le_trans (start hc hm ha h false) (cols hm he)
  · exact Nat.le_trans (finish hc hm ha h true) (cols hm he)
  · exact Nat.le_trans (finish hc hm ha h false) (cols hm he)

theorem gain_clock (hc : Verified) (hm : m≤18) (ha : rangeSize s n≤m) :
    n≤chart m ((m-(wordGrowthInt n (readColor s)).natAbs)/2) :=
  imbalance hc hm ha (seen_nodup (trace s) n) (seen_cover _ _)

theorem balanced (hc : Verified) (hm : m≤18) (ha : rangeSize s (cap m)≤m) :
    (wordGrowthInt (cap m) (readColor s)).natAbs + 2*ink m ≤ m := by
  have h₀ := both hc hm ha (seen_cover _ _) false
  have h₁ := both hc hm ha (seen_cover _ _) true
  have hs := partition s (sites s (cap m))
  have ht := partition (run s (cap m)) (sites s (cap m))
  have hg := growth (seen_cover s (cap m)) (seen_nodup (trace s) (cap m))
  change (sites s (cap m)).length≤m at ha
  change ink m≤(panel s (sites s (cap m)) false).length ∧
    ink m≤(panel (run s (cap m)) (sites s (cap m)) false).length at h₀
  change ink m≤(panel s (sites s (cap m)) true).length ∧
    ink m≤(panel (run s (cap m)) (sites s (cap m)) true).length at h₁
  change ((panel (run s (cap m)) (sites s (cap m)) true).length : Int) -
    (panel s (sites s (cap m)) true).length = _ at hg
  omega

theorem three (hc : Verified) (hm : m≤18) (ha : rangeSize s (cap m)≤m) :
    (wordGrowthInt (cap m) (readColor s)).natAbs ≤ 3 := by
  have h := balanced hc hm ha
  by_cases he : m=18
  · subst m
    have hp := parity s 55
    change (wordGrowthInt 55 (readColor s)).natAbs + 2*7 ≤ 18 at h
    change (wordGrowthInt 55 (readColor s)).natAbs ≤ 3
    omega
  · unfold ink at h
    omega

end LangtonsAnt.RangePower.Root.TraceBook.Endpoints
