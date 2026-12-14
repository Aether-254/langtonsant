import FrontierEight
import LowTwelve
import LowFloor

/-!
## Pointwise sixteen-mark floor, including outside every fixed finite set

The cutoff may depend on the initial state and on the excluded set.
The sixteen distinct marks may depend on time. This does not imply
that their number tends to infinity, or that any particular point is
eventually avoided.
-/

namespace LangtonsAnt.LowBlack
open VirginCorner

theorem outside_sixteen (s : State) (xs : List Point) :
    ∃ T, ∀ n ≥ T, ∀ ys : List Point,
      (∀ p, p ∉ xs → (run s n).board p = true → p ∈ ys) → 16 ≤ ys.length :=
  eight_charge.cover s xs

theorem escaping_sixteen (s : State) (xs : List Point) :
    ∃ T, ∀ n ≥ T, ∃ ys : List Point, ys.Nodup ∧ ys.length = 16 ∧
      ∀ p ∈ ys, p ∉ xs ∧ (run s n).board p = true :=
  eight_charge.escape s xs

theorem eventual_sixteen (s : State) : Floor s 16 := by
  simpa [Floor] using outside_sixteen s []

theorem Cluster.excess_sixteen {s : State} {k : Nat} (c : Cluster s k) :
    c.marks.length + 16 ≤ k := eight_charge.excess c

end LangtonsAnt.LowBlack
