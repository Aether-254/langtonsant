import OutriggerWindow

/-!
# Recover the horizontal tax exactly

An east start pays one unit of tax. An odd change of level
ends with a vertical pose and therefore no tax.
-/
namespace LangtonsAnt.Pigment.Ballast
open Palette Inlet Tack
open Cairn (chart)
open Wake (tax)
set_option maxHeartbeats 820000
variable {f : FiniteState} {s : State} {r : Direction} {o p q : Point}
  {K n i j t u v d : Nat} {H : Int}

theorem tax_mod (s : State) (r : Direction) (i : Nat) :
    (Bight.level r (run s i).pos+tax (run (chart s r) i).dir)%2=
      axisParity (chart s r) := by
  rw [←axisParity_run (chart s r) i,←Cairn.chart_pos]
  rfl

theorem Law.sharp (a : Law f K) (z : Record f.toState t r o)
    (b : (K:Int)<Bight.level r o) (l : t≤v) :
    score r (run f.toState v).pos-score r o≤(v:Int)-t+8-
      15*((Bight.level r (run f.toState v).pos-Bight.level r o)%2) := by
  have y := a.high
  have g : High f t r o := ⟨z,by omega⟩
  have h := a.charge z b l
  dsimp only at h
  rw [east g] at h
  have m := tax_mod f.toState r v
  have e := FinReach.aligned g
  unfold pulse at h
  unfold score
  have w : 0≤tax (run (chart f.toState r) v).dir ∧
      tax (run (chart f.toState r) v).dir≤1 := by unfold tax;split <;> omega
  omega

#print axioms tax_mod
#print axioms Law.sharp
end LangtonsAnt.Pigment.Ballast
