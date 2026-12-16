import EdgeGap
import EdgeChecked
import ArcCertified

namespace LangtonsAnt.Oblique
open Tilt

theorem Tube.edge_price {s : State} {a b W T : Nat} {L : Int}
    (h : Tube s T a b L W) (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b)
    (hf : FiniteSupport s.board) :
    18*b ≤ W + Flow.reachLength * delta a b + Nat.gcd (2*b) (delta a b) :=
  Flow.price Flow.checked h ha hb hn hf

/-- Already independent of the four-phase table. -/
theorem Tube.uniform_rising {s : State} {a b W T : Nat} {L : Int}
    (h : Tube s T a b L W) (ha : 0 < a) (hab : a < b)
    (hf : FiniteSupport s.board) : a < 2^264*(W-16*a) :=
  (Flow.price Flow.checked h ha (by omega) (by omega) hf).rising hab (h.arc_linear ha hab hf)

#print axioms Tube.edge_price
#print axioms Tube.uniform_rising
end LangtonsAnt.Oblique
