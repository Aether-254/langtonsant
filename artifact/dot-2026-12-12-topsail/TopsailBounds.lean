import TopsailFront
import TopsailAssume

/-!
# Twenty-seven updates per two fresh diagonal levels

From the three pair alternatives we get a finite-window upper bound,
not a statement of attainability or an asymptotic equality.
-/
namespace LangtonsAnt.Pigment.Topsail
open Palette Inlet Tack
open Cairn (chart)
set_option maxHeartbeats 810000
variable {f : FiniteState} {r : Direction} {o p : Point} {H : Int} {t u v w : Nat}

theorem count (a : Costs f) (z : Train f.toState r t o u p w)
    (b : 2*(radius f:Int)+3<Bight.level r o) (n : Nat)
    (h : Bight.level r p=Bight.level r o+2*(n:Int)) :
    t+27*n≤u+17 := by
  have y := ((tariff a).cap (by decide)).bound z (by omega)
  omega

theorem fromRecord (a : Costs f) (z : High f t r o) (l : t≤v) :
    27*(Bight.level r (run f.toState v).pos-Bight.level r o) ≤ 2*((v:Int)-t)+
      (if (Bight.level r (run f.toState v).pos-Bight.level r o)%2=0 then 34 else 9) := by
  have b := z.high
  have h := ((tariff a).cap (by decide)).window z.site (by omega) l
  split at h <;> split <;> omega

theorem untouched (a : Costs f) (b : 2*(radius f:Int)+3<H)
    (g : ∀ i<t, Bight.level r (run f.toState i).pos<H) (l : t≤v) :
    27*(Bight.level r (run f.toState v).pos-H) ≤ 2*((v:Int)-t)+
      (if (Bight.level r (run f.toState v).pos-H)%2=0 then 34
       else if (H+1)%2=axisParity (chart f.toState r) then 9 else 59) := by
  have h := ((tariff a).cap (by decide)).frontier (H:=H) (by decide) (by omega) g l
  split at h
  · split <;> omega
  split
  · omega
  split at h <;> split <;> omega

#print axioms count
#print axioms fromRecord
#print axioms untouched
end LangtonsAnt.Pigment.Topsail
