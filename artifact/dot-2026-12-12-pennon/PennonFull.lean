import BoomFront

/-!
# Conditional full-time bound at the rate 28

One threshold works for every chart, all eligible starting
records and all endpoints. As in BOOM, the frontier version
allows the first forbidden level to be unaligned.
-/
namespace LangtonsAnt.Pigment.Pennon
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

open Cairn (chart)

theorem exact_window {K : Nat} (b : BoomRate.Rule f K 28 8) :
    ∀ r t o v, (K:Int)<Bight.level r o → Record f.toState t r o → t≤v →
      14*(Bight.level r (run f.toState v).pos-Bight.level r o) ≤ (v:Int)-t+
        (if (Bight.level r (run f.toState v).pos-Bight.level r o)%2=0 then 8 else -5) := by
  intro r t o v h z l
  have g := b.window z h l
  split at g <;> split <;> omega

theorem exact_frontier {K : Nat} (b : BoomRate.Rule f K 28 8) :
    ∀ r H t v, (K:Int)<H → (∀ i<t, Bight.level r (run f.toState i).pos<H) → t≤v →
      14*(Bight.level r (run f.toState v).pos-H) ≤ (v:Int)-t+
        (if (Bight.level r (run f.toState v).pos-H)%2=0 then 8
         else if (H+1)%2=axisParity (chart f.toState r) then -5 else 21) := by
  intro r H t v y g l
  have h := b.frontier (H:=H) (by decide) y g l
  split at h
  · split <;> omega
  split
  · omega
  split at h <;> split <;> omega

#print axioms exact_window
#print axioms exact_frontier
end LangtonsAnt.Pigment.Pennon
