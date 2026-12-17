import OutriggerAligned

/-!
# Any observation after a high record

For a positive odd gain in level use the first aligned level
one unit higher. The extra update is canceled in the horizontal
clock; the two-level charge thus rounds the gain upward.
-/
namespace LangtonsAnt.Pigment.Ballast
open Palette Inlet Tack
open Cairn (chart)
open Wake (tax)
set_option maxHeartbeats 820000
variable {f : FiniteState} {s : State} {r : Direction} {o p q : Point}
  {K n i j t u v d : Nat} {H : Int}

theorem Law.charge (a : Law f K) (z : Record f.toState t r o)
    (b : (K:Int)<Bight.level r o) (l : t≤v) :
    let y := Bight.level r (run f.toState v).pos-Bight.level r o
    14*(y+y%2)+pulse f.toState r v-pulse f.toState r t≤(v:Int)-t+8 := by
  let H := Bight.level r (run f.toState v).pos
  let y := H-Bight.level r o
  change 14*(y+y%2)+_ - _≤_
  by_cases e : y≤0
  · have w := pulse_travel f.toState r l
    omega
  let n := (y/2).toNat
  have j : H=Bight.level r o+y := by unfold y;omega
  by_cases h : y%2=0
  · have k := a.cross z b n (j:=v) (v:=v) (by omega)
      (by change _≤H;unfold n;omega)
    unfold n at k;omega
  have x := a.high
  have c := FinReach.aligned (show High f t r o from ⟨z,by omega⟩)
  obtain ⟨k,u,g⟩ := FinReach.forward (f:=f) (r:=r) (v:=v) (H:=H)
    (by omega) (by omega) (Int.le_refl _)
  have w := a.cross z b (n+1) u (by unfold n;omega)
  unfold n at w;omega

theorem Law.window (a : Law f K) (z : Record f.toState t r o)
    (b : (K:Int)<Bight.level r o) (l : t≤v) :
    score r (run f.toState v).pos-score r o≤(v:Int)-t+8-
      14*((Bight.level r (run f.toState v).pos-Bight.level r o)%2) := by
  have h := a.charge z b l
  have y := a.high
  have k := east (show High f t r o from ⟨z,by omega⟩)
  have m := toll f.toState r v
  unfold score;omega

#print axioms Law.charge
#print axioms Law.window
end LangtonsAnt.Pigment.Ballast
