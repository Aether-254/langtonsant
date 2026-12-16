import BoomFront
import BoomTariff

/-!
# Twenty-five updates per two fresh diagonal levels

This is an unconditional finite-window upper bound on advance,
not a statement of attainability or an asymptotic equality.
-/
namespace LangtonsAnt.Pigment.BoomRate
open Palette Inlet Tack
open Cairn (chart)
set_option maxHeartbeats 810000
variable {f : FiniteState} {r : Direction} {o p : Point} {H : Int} {t u v w : Nat}

theorem window (z : High f t r o) (l : t≤v) :
    25*(Bight.level r (run f.toState v).pos-Bight.level r o) ≤ 2*((v:Int)-t)+
      (if (Bight.level r (run f.toState v).pos-Bight.level r o)%2=0 then 30 else 7) := by
  have b := z.high
  have h := (rate f).window z.site (by omega) l
  split at h <;> split <;> omega

theorem frontier (b : 2*(radius f:Int)+3<H)
    (g : ∀ i<t, Bight.level r (run f.toState i).pos<H) (l : t≤v) :
    25*(Bight.level r (run f.toState v).pos-H) ≤ 2*((v:Int)-t)+
      (if (Bight.level r (run f.toState v).pos-H)%2=0 then 30
       else if (H+1)%2=axisParity (chart f.toState r) then 7 else 53) := by
  have h := (rate f).frontier (H:=H) (by decide) (by omega) g l
  split at h
  · split <;> omega
  split
  · omega
  split at h <;> split <;> omega

#print axioms window
#print axioms frontier
end LangtonsAnt.Pigment.BoomRate
