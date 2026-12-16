import PennonPair
import BoomLedger

/-!
# A conditional pair rate above one uniform threshold

The sole exclusion used is that the SILL opening cannot occur
cofinally. The absence of arbitrarily distant direct two-mark
completions suffices for this exclusion.
-/
namespace LangtonsAnt.Pigment.Pennon
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

open Palette (radius)

/-- Only short non-20 gaps need to be excluded. -/
def Isolated (f : FiniteState) (K : Nat) : Prop :=
  ∀ r t u o p, (K:Int)<Bight.level r o → Span f r t u o p → u<t+24 → u=t+20

theorem pair {K : Nat} (a : Isolated f K) (b : (K:Int)<Bight.level r o)
    (z : Span f r t u o p) (l : u<t+28) (w : Span f r u v p q) : t+58≤v := by
  by_cases h : u<t+24
  · have y := a _ _ _ _ _ b z h
    have g := gap z y w
    omega
  have g := Brail.next z l w
  omega

theorem rule {K : Nat} (h : 2*(radius f:Int)+3≤K) (a : Isolated f K) :
    BoomRate.Rule f K 28 8 := by
  refine ⟨h,?_,?_⟩
  · intro r t u o p b z
    by_cases l : u<t+24
    · have e := a _ _ _ _ _ b z l
      omega
    omega
  intro r t u v o p q b z l w
  have g := pair a b z l w
  omega

theorem rate (a : ¬Quay.Direct f 2) : ∃ K, BoomRate.Rule f K 28 8 := by
  obtain ⟨K,b⟩ := Mast.obstruction a
  refine ⟨max K (2*radius f+3),rule (by omega) ?_⟩
  intro r t u o p h
  exact b r t u o p (by omega)


#print axioms pair
#print axioms rule
#print axioms rate
end LangtonsAnt.Pigment.Pennon
