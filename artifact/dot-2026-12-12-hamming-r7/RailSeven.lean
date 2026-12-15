import RailBilling

/-!
# Uniform finite occupation through Hamming radius seven

All bounds concern complete boards. Neither the trajectory's starting
board nor the fixed comparison board requires finite support.
-/
namespace LangtonsAnt.Hamming.Rails

theorem five : Uniform 5 23576452 := through_seven four (by decide)
theorem six : Uniform 6 32346892148 := through_seven five (by decide)
theorem seven : Uniform 7 44379936027060 := through_seven six (by decide)

end LangtonsAnt.Hamming.Rails

namespace LangtonsAnt.Hamming

theorem five_bound (c : Board) (s : State) (n : Nat) :
    count (Ball c 5) s n ≤ 2310492296 := Rails.compress Rails.five c s n

theorem six_bound (c : Board) (s : State) (n : Nat) :
    count (Ball c 6) s n ≤ 4140402194944 := Rails.compress Rails.six c s n

theorem seven_bound (c : Board) (s : State) (n : Nat) :
    count (Ball c 7) s n ≤ 7189549636383720 := Rails.compress Rails.seven c s n

theorem seven_finite (c : Board) (s : State) : ∃ T, ∀ n ≥ T, ¬ Ball c 7 (run s n) :=
  eventual_avoid (seven_bound c s)

theorem escaping_difference_eight (s : State) (c : Board) (xs : List Point) :
    ∃ T, ∀ n ≥ T, ∀ ys : List Point,
      (∀ p, p ∉ xs → (run s n).board p ≠ c p → p ∈ ys) → 8 ≤ ys.length :=
  Rails.escape seven_bound s c xs

end LangtonsAnt.Hamming
