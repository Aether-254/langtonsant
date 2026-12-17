import OutriggerMotion

/-!
# Weighted cost of reaching any aligned level

The first arrival used for the train may precede the time
of observation, coincide with it, or occur one update later.
The overshoot case cancels exactly in the horizontal clock.
-/
namespace LangtonsAnt.Pigment.Ballast
open Palette Inlet Tack
open Cairn (chart)
open Wake (tax)
set_option maxHeartbeats 820000
variable {f : FiniteState} {s : State} {r : Direction} {o p q : Point}
  {K n i j t u v d : Nat} {H : Int}

theorem after (z : High f u r p) (l : u≤v+1) :
    pulse f.toState r v-pulse f.toState r u≤(v:Int)-u := by
  by_cases h : u≤v
  · exact pulse_travel _ _ h
  rw [show u=v+1 by omega] at z ⊢
  rw [last_step z]
  omega

theorem Law.cross (a : Law f K) (z : Record f.toState t r o)
    (b : (K:Int)<Bight.level r o) (n : Nat) (l : j≤v+1)
    (h : Bight.level r o+2*(n:Int)≤Bight.level r (run f.toState j).pos) :
    28*(n:Int)+pulse f.toState r v-pulse f.toState r t≤(v:Int)-t+8 := by
  have x := a.high
  have g : High f t r o := ⟨z,by omega⟩
  obtain ⟨u,p,d,m,y,w⟩ := FinReach.through g n h
  have e : High f u r p := ⟨y.ends.2.1,by omega⟩
  have q := a.train y b
  have k := after (v:=v) e (by omega)
  rw [east e] at k
  rw [east g]
  unfold score at q
  omega

#print axioms after
#print axioms Law.cross
end LangtonsAnt.Pigment.Ballast
