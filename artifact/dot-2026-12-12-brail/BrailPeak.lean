import BrailBow
import JibPeak

/-!
# No height-zero contact at index fourteen

An early western climb forces a westward retreat through 18.
The only remaining credit is then the origin, too far east to
be reached at 24. Initial whiteness of the high site is explicit.
-/
namespace LangtonsAnt.Pigment.Brail
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
open Davit
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem peak (a : Dock s x) (b : s.board (-3,3)=false) :
    weight (run s 14).pos≠0 := by
  intro w
  have v := Jib.climb (Jib.detour a.lamps a.pale a.off w) w
  obtain ⟨_,q,_,h,_⟩ := v.lower a.lamps a.pale b
  have m := west (i:=24) h (by decide)
  rw [a.atP] at m
  simp only at m
  rcases credit a with y|⟨_,g⟩|k
  · omega
  · have c := v.below a.lamps 12 (by decide) (by decide)
    rw [g.base.atP] at c;exact absurd c (by decide)
  rw [q.atP,Prod.mk.injEq] at k
  omega

#print axioms peak
end LangtonsAnt.Pigment.Brail
