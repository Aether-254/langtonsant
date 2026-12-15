import EndCompass
import TraceBook

/-!
# The terminal ink grid and net turn-balance constraints

The terminal black budget is an alternative to the initial black
budget. Existence under both budgets at once is not asserted.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Endpoints
open Mouth.Pocket.Ten (rangeSize)

variable {s : State} {m n M : Nat}

theorem terminal (hm : m≤18) :
    (∃ t, FiniteSupport t.board ∧ InkAtMost (run t n) M ∧ rangeSize t n≤m)
      ↔ n≤chart m M :=
  terminal_exact checked trials hm

theorem turn_price (hm : m≤18) (ha : rangeSize s n≤m) :
    n≤chart m ((m-(wordGrowthInt n (readColor s)).natAbs)/2) :=
  gain_clock checked hm ha

theorem maximal (hm : m≤18) (ha : rangeSize s (cap m)≤m) :
    (wordGrowthInt (cap m) (readColor s)).natAbs ≤ 3 ∧
      ((run s (cap m)).dir=s.dir ↔ wordGrowthInt (cap m) (readColor s)=0) :=
  ⟨three checked hm ha,same checked hm ha⟩

theorem odd_turn (hm : m≤18) (ha : rangeSize s (cap m)≤m)
    (ho : cap m%2=1) : (run s (cap m)).dir≠s.dir := by
  intro hd
  have ht := (same checked hm ha).mp hd
  have hp := parity s (cap m)
  omega

theorem maximal_eighteen (ha : rangeSize s 55≤18) :
    (run s 55).dir≠s.dir ∧
    ((wordGrowthInt 55 (readColor s)).natAbs=1 ∨
      (wordGrowthInt 55 (readColor s)).natAbs=3) := by
  rw [show 55=cap 18 by decide] at ha ⊢
  have ht := three checked (Nat.le_refl 18) ha
  have hp := parity s (cap 18)
  have hu : cap 18%2=1 := by decide
  exact ⟨odd_turn (Nat.le_refl 18) ha hu,by omega⟩

theorem nonzero_sixteen (ha : rangeSize s n≤16) (hd : (run s n).dir=s.dir)
    (hg : wordGrowthInt n (readColor s)≠0) : n≤44 := by
  obtain ⟨_,hu⟩ := nonzero checked (by decide : 16≤18) ha hd hg
  change n≤45 at hu
  have hp := parity s n
  have ht := compass s n
  rw [hd] at ht
  omega

end LangtonsAnt.RangePower.Root.TraceBook.Endpoints
