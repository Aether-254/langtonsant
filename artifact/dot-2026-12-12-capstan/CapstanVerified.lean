import CapstanAbstract
import AxisTenTransfer

/-!
# Trace diameter from actual queried initial sites

This adapter instantiates the single missing fresh-side
bill by the existing eleven-entry theorem. The board may
be infinite and the observations may be in either order.
-/
namespace LangtonsAnt.Foreland.Capstan
open Plimsoll
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

theorem bill : FreshBill := by
  intro s w N n e
  have a := FreshPieces.Tenth.fresh_total (s:=s) (X:=s.pos.1+1) (N:=N) (n:=n)
    (by omega) (fun p k => w p (by omega)) (show x s N=(run s N).pos.1 from rfl)
    (by omega)
  exact Nat.le_trans (Nat.le_add_right _ _) a

theorem rates : Pair := bill.pair

theorem signed_span (r : Direction) (m : i≤N) (n : j≤N) :
    42*(axis r (run s i).pos-axis r (run s j).pos).natAbs ≤
      N+615+320*price (rotateState r s) N :=
  rates.rotated r m n

theorem diameter (m : i≤N) (n : j≤N) :
    42*box (run s i).pos (run s j).pos ≤ N+615+320*(active s N).length :=
  rates.diameter m n

theorem window (s : State) (k : Nat) (m : i≤N) (n : j≤N) :
    42*box (run s (k+i)).pos (run s (k+j)).pos ≤
      N+615+320*(active (run s k) N).length :=
  bill.window s k m n

theorem displacement (s : State) (N : Nat) :
    42*box (run s N).pos s.pos ≤ N+321+320*(active s N).length :=
  rates.endpoint s N

#print axioms bill
#print axioms rates
#print axioms signed_span
#print axioms diameter
#print axioms window
#print axioms displacement
end LangtonsAnt.Foreland.Capstan
