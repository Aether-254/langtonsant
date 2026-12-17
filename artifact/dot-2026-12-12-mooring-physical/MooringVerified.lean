import CapstanVerified
import MooringPlane

/-!
# Location-sensitive invoices on arbitrary boards

This final adapter uses only the accepted fresh-side
bill. Charges depend on the initial ink actually queried
before the last observation, not the number of black reads.
No finiteness assumption on the initial board is needed.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

/-- At the actual rightmost observation the number of stretches
is one plus the number of distinct interior active projections,
unless the excursion has zero length. -/
theorem gaps_at_peak (v : ∀ k≤N, x s k≤x s i) (m : i≤N) :
    let r := gain s i
    let k := if r=0 then 0 else (front s N).length+1
    Split r k (gaps s N r) ∧
    tariff r k ≤ invoice s N r ∧ invoice s N r ≤ flux s s.pos.1 N :=
  at_peak bill v m

/-- Opposite observations can occur in either temporal order. -/
theorem physical (m : i≤N) (n : j≤N) :
    4*(invoice s N (gain s i)+invoice (back s) N (gain (back s) j))+phase s≤
      N+2*(x s N-s.pos.1).natAbs+phase (run s N) :=
  simultaneous bill m n

/-- When the two count-only lower bounds exhaust the joint bill,
both position splits must minimize their arithmetic fees AND both
actual outward fluxes must equal those fees. -/
theorem physical_equal (m : i≤N) (n : j≤N) :
    4*(quota s N (gain s i)+quota (back s) N (gain (back s) j))+phase s =
      N+2*(x s N-s.pos.1).natAbs+phase (run s N) ↔
    Perfect s N (gain s i) ∧ Perfect (back s) N (gain (back s) j) :=
  equality bill m n

/-- East, west, north and south from one common initial board. -/
theorem full_board {l : Nat} (p : i≤N) (q : j≤N) (t : k≤N) (u : l≤N) :
    2*(along s N i j+along (turnSide s) N k l) ≤
      N+((run s N).pos.1-s.pos.1).natAbs+((run s N).pos.2-s.pos.2).natAbs :=
  plane bill p q t u

#print axioms gaps_at_peak
#print axioms physical
#print axioms physical_equal
#print axioms full_board
end LangtonsAnt.Foreland.Mooring
