import BoomLedger
import ReevePair

/-!
# The 26/16 pairing tariff

This is an unconditional finite-window upper bound on advance,
not a statement of attainability or an asymptotic equality.
-/
namespace LangtonsAnt.Pigment.ReeveRate
open Palette Inlet Tack
open BoomRate (Rule)
set_option maxHeartbeats 810000
variable {f : FiniteState} {r : Direction} {o p : Point} {H : Int} {t u v w : Nat}

theorem rate (f : FiniteState) : Rule f (2*radius f+3) 26 16 where
  high := by omega
  floor := by
    intro r t u o p h z
    rcases Wake.roster z with ⟨_,a,_⟩|⟨_,_,a,_⟩|⟨_,_,a,_⟩|⟨_,a⟩ <;> omega
  pair := by
    intro r t u v o p q h z l y
    exact (Reeve.pair z (by omega) y).1

theorem steps (z : Train f.toState r t o u p w)
    (b : 2*(radius f:Int)+3<Bight.level r o) (n : Nat)
    (h : Bight.level r p=Bight.level r o+2*(n:Int)) :
    t+26*n≤u+16 := by
  have y := (rate f).bound z (by omega)
  omega

#print axioms rate
#print axioms steps
end LangtonsAnt.Pigment.ReeveRate
