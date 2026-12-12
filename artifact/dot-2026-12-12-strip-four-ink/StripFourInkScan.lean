import StripFourInkRates
import StripFourPath

/-!
# Local witnesses for the black-budget bound

The upper and lower sides are charged in opposite orientations.
The +34 and +58 offsets adapt the general local checker to this
potential. A horizontal initial heading needs no credit at all for
the starting row.
-/

namespace LangtonsAnt.StripFour.Tariff.Ink
open Return

def count (p : Bool) (r : Row) : Nat :=
  (p != r.a).toNat + (p != r.b).toNat + (p != r.c).toNat + (p != r.d).toNat

def shift (p : Bool) (k : Nat) : Rate → Rate
  | .dead => .dead
  | .node f l h => .node (fun _ => f p.toNat + k) (shift p k l) (shift p k h)

def bank (p : Bool) (k : Nat) : Rate := shift p k rate

def signs (p : Bool) (r : Row) : Bool :=
  let b := bank (!p) (30 * count p r)
  let a := bank p 58
  let h := bank (!p) 0
  scan false 48 (bank p 34) b r .below 0 &&
  ((scan true 48 a b r (.here true false) 0 &&
    scan true 48 a b r (.here true true) 0) &&
   (scan true 48 a b r (.here false false) 0 &&
    scan true 48 a b r (.here false true) 0)) &&
  ((scan true 48 (a.next false) h r .below 1 &&
    scan true 48 (a.next true) h r .below 1) &&
   (scan true 48 a (h.next false) r .above 1 &&
    scan true 48 a (h.next true) r .above 1))

set_option maxHeartbeats 8000000 in
theorem coverage : ∀ x : Bool, covers 22 (root.next x) root (rate.next x)=true := by
  decide +kernel

end LangtonsAnt.StripFour.Tariff.Ink
