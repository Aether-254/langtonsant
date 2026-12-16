import BoomStart
import BoomOuter
import SparPair
import YokeBound

/-!
# A ten-step first-record gap forces at least forty next

The apparently possible site at time 33 lies above the
starting height; first arrival at the next record, not a
postulated empty board, rules it out. The 50-update inequality
requires two actual consecutive spans in a fixed chart.
-/
namespace LangtonsAnt.Pigment.Boom
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem underLevel (w : Span f r u v p q) (l : u+i+1<v) :
    weight (run (viewed f.toState u r p) i).pos≤0 := by
  have e := w.last.arrival (by have y := w.high.high;omega)
  have h := e.one l
  have y := (Inlet.offset r p f.toState (u+i)).symm.trans
    (Inlet.offset r q f.toState (u+i))
  rw [w.rise] at y
  rw [viewed,←run_add]
  omega

theorem gap (z : Span f r t u o p) (l : u=t+10) (w : Span f r u v p q) :
    u+40≤v := by
  have b := Spar.gap z l w
  have c := Mast.parity w
  apply Nat.le_of_not_gt
  intro m
  apply impossible (extent z l) (Spar.anchor (j:=36) w (by omega)).1
  intro h
  have a := underLevel (i:=33) w (by omega)
  rw [h] at a
  exact absurd a (by decide)

theorem pair (z : Span f r t u o p) (l : u<t+26) (w : Span f r u v p q) :
    t+50≤v ∧ u+32≤v := by
  have g := Mast.parity z
  have b := Yoke.next z (by omega) w
  refine ⟨?_,b⟩
  rcases Wake.roster z with ⟨_,a,_⟩|⟨_,_,a,_⟩|⟨_,_,a,_⟩|⟨_,a⟩
  · have h := gap z a w;omega
  · omega
  · omega
  omega

#print axioms underLevel
#print axioms gap
#print axioms pair
end LangtonsAnt.Pigment.Boom
