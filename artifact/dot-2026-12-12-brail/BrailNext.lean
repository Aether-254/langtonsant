import BrailShelf
import ReeveBare

/-!
# A common 34-update delay through gap 26

Only the common three-count receipt is needed here.
If started high in a fixed chart, no two consecutive
record gaps can both be below 28 updates.
-/
namespace LangtonsAnt.Pigment.Brail
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
open Davit
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem all (z : Span f r t u o p) (l : u<t+28) :
    Ready f.toState u r p ∧ (∀ y, 3≤y → profile f.toState u r p y=0) := by
  have h := Mast.parity z
  by_cases b : u≤t+24
  · exact Jib.all z b
  have w := footprint z (by omega)
  exact ⟨w.1,w.2.1⟩

theorem bare (z : Span f r t u o p) (l : u<t+28) : Jib.Bare f.toState u r p := by
  obtain ⟨h,w⟩ := all z l
  exact ⟨h,w 3 (by decide),w 4 (by decide)⟩

theorem next (z : Span f r t u o p) (l : u<t+28) (w : Span f r u v p q) :
    u+34≤v := Reeve.bound w (bare z l)

theorem pair (z : Span f r t u o p) (l : u<t+28) (w : Span f r u v p q)
    (m : t+22≤u) : t+56≤v := by
  have a := next z l w
  omega

#print axioms all
#print axioms bare
#print axioms next
#print axioms pair
end LangtonsAnt.Pigment.Brail
