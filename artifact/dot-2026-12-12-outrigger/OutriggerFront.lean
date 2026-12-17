import OutriggerParity

/-!
# An untouched signed-level frontier

H need not be aligned; the first eligible record then lies at
H+1, and odd endpoint gains require fourteen extra steps of
vertical credit instead of giving a refund.
-/
namespace LangtonsAnt.Pigment.Ballast
open Palette Inlet Tack
open Cairn (chart)
open Wake (tax)
set_option maxHeartbeats 820000
variable {f : FiniteState} {s : State} {r : Direction} {o p q : Point}
  {K n i j t u v d : Nat} {H : Int}

theorem Law.frontier (a : Law f K) (b : (K:Int)<H)
    (g : ∀ i<t, Bight.level r (run f.toState i).pos<H) (l : t≤v) :
    let y := Bight.level r (run f.toState v).pos-H
    14*y+pulse f.toState r v-pulse f.toState r t ≤ (v:Int)-t+8+
      (if y%2=0 then 0 else if (H+1)%2=axisParity (chart f.toState r) then -14 else 14) := by
  dsimp only
  have y := a.high
  by_cases h : Bight.level r (run f.toState v).pos≤H
  · have w := pulse_travel f.toState r l
    split
    · omega
    split <;> omega
  have start : ∀ {j p}, Record f.toState j r p → H≤Bight.level r p →
      pulse f.toState r j-pulse f.toState r t≤(j:Int)-t := by
    intro j p z m
    apply pulse_travel
    exact Nat.le_of_not_lt fun k => by
      have w := g j k
      rw [z.endAt] at w;omega
  by_cases e : (H+1)%2=axisParity (chart f.toState r)
  · obtain ⟨j,p,w,z,m⟩ := FinReach.pick (f:=f) (v:=v) (r:=r) (H:=H) (by omega) e (by omega)
    have s := start z (by omega)
    have d := a.charge z (by omega) w
    dsimp only at d
    rw [m] at d
    simp only [e, ↓reduceIte]
    split <;> omega
  · have phase := Cairn.phase f.toState r
    unfold Cairn.bit at phase
    obtain ⟨j,p,w,z,m⟩ := FinReach.pick (f:=f) (v:=v) (r:=r) (H:=H+1)
      (by omega) (by omega) (by omega)
    have s := start z (by omega)
    have d := a.charge z (by omega) w
    dsimp only at d
    rw [m] at d
    simp only [e, ↓reduceIte]
    split <;> omega

#print axioms Law.frontier
end LangtonsAnt.Pigment.Ballast
