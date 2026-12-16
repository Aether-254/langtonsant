import DinghyArrival

/-!
# Every prefix price on the actual pair

The indices below are zero-based. Prefix length n charges the
mark first queried at k exactly when k<n.
-/
namespace LangtonsAnt.Pigment.Dinghy
open Ledger Strata
set_option maxHeartbeats 810000

def debit (n k : Nat) := if k<n then 1 else 0

theorem fee (n j : Nat) (p : Point) (L : List (Point × Nat)) :
    (prior ((p,j)::L) n).length=debit n j+(prior L n).length := by
  by_cases h : j<n <;> simp [prior,debit,h,Nat.add_comm]

theorem empty (n : Nat) : (prior [] n).length=0 := rfl

theorem prices (n : Nat) :
    price (trace source) n = debit n 3 + debit n 4 + debit n 28 ∧
    price (trace edited) n = price (trace source) n + debit n 132 + debit n 222 := by
  rw [start.cost,paid.cost]
  simp only [five,firstThree,List.cons_append,List.nil_append,fee,empty]
  omega

theorem transitions :
    price (trace edited) 132=3 ∧ price (trace edited) 133=4 ∧
    price (trace edited) 222=4 ∧ price (trace edited) 223=5 := by
  simp only [paid.cost]
  decide

theorem four (n : Nat) :
    price (trace edited) n=4 ↔ 133≤n ∧ n≤222 := by
  rw [(prices n).2,(prices n).1]
  unfold debit
  split <;> split <;> split <;> split <;> split <;> omega

theorem threshold (n : Nat) :
    price (trace edited) n=5 ↔ 223≤n := by
  rw [(prices n).2,(prices n).1]
  unfold debit
  split <;> split <;> split <;> split <;> split <;> omega

#print axioms fee
#print axioms prices
#print axioms transitions
#print axioms four
#print axioms threshold
end LangtonsAnt.Pigment.Dinghy
