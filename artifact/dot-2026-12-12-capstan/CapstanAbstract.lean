import CapstanPoint
import CapstanBill

/-!
# Abstract diameter from one fresh crossing bill

No graph or numerical replay is used in this reduction.
The only remaining input is the established fresh-side
crossing count from AxisTenTransfer.
-/
namespace LangtonsAnt.Foreland.Capstan
open Plimsoll
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

theorem FreshBill.pair (a : FreshBill) : Pair := by
  constructor
  · apply a.recover
    intro n
    have z := FreshPieces.due_bound n;omega
  apply a.recover
  intro n
  have z := FreshPieces.due_bound n;omega

theorem FreshBill.window (a : FreshBill) (s : State) (k : Nat) (m : i≤N) (n : j≤N) :
    42*box (run s (k+i)).pos (run s (k+j)).pos ≤
      N+615+320*(active (run s k) N).length := by
  rw [run_add,run_add s k j]
  exact a.pair.diameter m n

#print axioms FreshBill.pair
#print axioms FreshBill.window
end LangtonsAnt.Foreland.Capstan
