import AtollCertified
import HarborParity

/-!
# Two-lane directed prices for a low face

At a row with aligned transits and a single matched white on each
side, shift one unit from the upward side to the downward side. This
is exactly where the four-white proof for larger winding allowed a
two-lane exception. Color and parity constraints continue to apply.
-/
namespace LangtonsAnt.OddTransit.Lagoon
open TwoCellDiagonal Wall
open Ray (Roster)
open RankPorts.Peek (bit)
variable {P : Nat} {r : Nat → Bool} {t : Int}

def fee (s : Bool) (e m : Nat) (z : Bool) :=
  min 4 (e + if z then if m=1 then if s then 1 else 3 else 2 else 3-m)

def cost (q : Roster P r t) (s : Bool) :=
  fee s (q.extra s).length (q.matched s) q.align

theorem paid (q : Roster P r t) : cost q false + cost q true ≤ visits P r t := by
  have hm := q.count
  have hc := q.total_eq
  unfold cost fee
  cases q.align <;> simp <;> grind

theorem bounds (q : Roster P r t) (s : Bool) :
    1 ≤ cost q s ∧ cost q s ≤ 4 ∧
      (Harbor.tag q s=1 → 2 ≤ cost q s) ∧
      (Harbor.tag q s=0 → s=false → cost q s<3 →
        Atoll.crowded (q.extra s).length (q.matched s) q.align) := by
  have hm := q.limit s
  unfold cost fee Atoll.crowded Harbor.tag bit
  cases s <;> cases q.align <;> simp only [Bool.false_eq_true,↓reduceIte] <;> grind

end LangtonsAnt.OddTransit.Lagoon
