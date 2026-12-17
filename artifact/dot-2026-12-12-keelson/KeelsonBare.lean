import KeelsonAxis
import ReeveBare

/-!
# The stronger receipt on the next span

The three-count Bare receipt guarantees a west entry at 20.
For gaps of at least 36 the full 36-update weighted cost
is due; a 34 gap still pays at least 32.
-/
namespace LangtonsAnt.Pigment.Keelson
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v D : Nat} {x y : Int}

theorem bare (z : Span f r t u o p) (a : Jib.Bare f.toState t r o) :
    X r p-X r o≤1 ∨ 2*(X r p-X r o)+36≤(u:Int)-t := by
  have b := Jib.chart z.first a
  have h := price (D:=28) z (ready b.start (by decide) b.trace)
  omega

theorem reserve (z : Span f r t u o p) (a : Jib.Bare f.toState t r o) :
    2*(X r p-X r o)+32≤(u:Int)-t := by
  have b := bare z a
  have m := Reeve.bound z a
  omega

theorem full (z : Span f r t u o p) (a : Jib.Bare f.toState t r o) (l : t+36≤u) :
    2*(X r p-X r o)+36≤(u:Int)-t := by
  have b := bare z a
  have h := (credit z).1
  omega

#print axioms bare
#print axioms reserve
#print axioms full
end LangtonsAnt.Pigment.Keelson
