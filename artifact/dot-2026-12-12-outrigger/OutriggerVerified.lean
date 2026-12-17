import BallastTrain
import PennonPair
import OutriggerAxes

/-!
# Weighted obstruction to distant two-mark completion

The assumption concerns the fixed initial finite state.
All endpoints and chart choices share the same threshold.
Neither non-completable states nor translating tails with a
given positive lag are asserted to exist.
-/
namespace LangtonsAnt.Pigment.Ballast
open Palette Inlet Tack
open Cairn (chart)
open Wake (tax)
set_option maxHeartbeats 820000
variable {f : FiniteState} {s : State} {r : Direction} {o p q : Point}
  {K n i j t u v d : Nat} {H : Int}

theorem conditional (h : ¬Quay.Direct f 2) : ∃ K, Law f K := by
  obtain ⟨K,a⟩ := Mast.obstruction h
  refine ⟨max K (2*radius f+3),Rule.law ⟨by omega,?_,?_⟩⟩
  · intro r t u o p b z
    by_cases l : u<t+24
    · exact .inl (a r t u o p (by omega) z l)
    exact .inr (by omega)
  intro r t u v o p q _ z l w
  refine ⟨Brail.bare z l,?_⟩
  intro e
  have m := Pennon.gap z e w
  omega

theorem translation (h : ¬Quay.Direct f 2) {T P : Nat} (d : Cairn.Shift f.toState T P p) :
    Box p P := by
  obtain ⟨_,a⟩ := conditional h
  exact a.box d

theorem outside {T P : Nat} (d : Cairn.Shift f.toState T P p) (b : ¬Box p P) :
    Quay.Direct f 2 := Classical.byContradiction fun h => b (translation h d)

theorem excess (b : ∀ C : Nat, ∃ r, ∃ j : Nat, (j:Int)+C+2*X r f.toState.pos <
      score r (run f.toState j).pos) : Quay.Direct f 2 := by
  apply Classical.byContradiction
  intro h
  obtain ⟨K,a⟩ := conditional h
  obtain ⟨r,j,c⟩ := b (14*K+37)
  have g := a.origin r j
  omega

#print axioms conditional
#print axioms translation
#print axioms outside
#print axioms excess
end LangtonsAnt.Pigment.Ballast
