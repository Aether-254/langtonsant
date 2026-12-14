import TriCheck

namespace LangtonsAnt.ExposedColumn.Trio.Certified

/-- Decode a list of 15-bit first-column masks to its characteristic vector. -/
def decode : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, z => (1 <<< (z % 32768)) ||| decode n (z >>> 15)

end LangtonsAnt.ExposedColumn.Trio.Certified
