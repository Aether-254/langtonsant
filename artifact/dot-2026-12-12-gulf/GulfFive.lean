import GulfDirected

/-!
# The five-white seam filter

Use the two square tests and remove the simultaneous b-to-V and
d-to-C return. The lower odd layer has exactly one of its two
possible matched tokens; the upper layer supplies both.
-/
namespace LangtonsAnt.OddTransit.Gulf
open Comet Comet.Node

def allow (z : Mode) (al : Bool) (l u : List Node) : Bool :=
  squareOK z (path false l) && squareOK z (path true u) &&
  admit z al l u && decide (¬((b,V)∈edges l u ∧ (d,C)∈edges l u))

def safe (z : Mode) (al p : Bool) :=
  Shore.scan (allow z al) (Shore.pool true p) [] 5

end LangtonsAnt.OddTransit.Gulf
