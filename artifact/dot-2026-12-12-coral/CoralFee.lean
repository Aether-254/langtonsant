import AtollCertified
namespace LangtonsAnt.OddTransit.Coral
open TwoCellDiagonal Light Current Pelagic Wall
open Ray (Roster)
variable {P : Nat} {r : Nat → Bool} {t : Int}

def fee (e m : Nat) (z : Bool) := min 4 (e + if z then 2 else 3-m)

def cost (q : Roster P r t) (s : Bool) :=
  fee (q.extra s).length (q.matched s) q.align

theorem paid (q : Roster P r t) : cost q false + cost q true ≤ visits P r t := by
  have hm := q.count
  have hc := q.total_eq
  unfold cost fee
  split <;> omega

theorem bounds (q : Roster P r t) (s : Bool) :
    1 ≤ cost q s ∧ cost q s ≤ 4 ∧
      (cost q s < 2 → Atoll.crowded (q.extra s).length (q.matched s) q.align) ∧
      4+cost q s ≤ 6+(q.extra s).length+(if q.matched s=0 ∧ q.align=false then 1 else 0) := by
  have hm := q.limit s
  unfold cost fee Atoll.crowded
  cases q.align <;> simp only [Bool.false_eq_true,↓reduceIte] <;> split <;> grind

end LangtonsAnt.OddTransit.Coral
