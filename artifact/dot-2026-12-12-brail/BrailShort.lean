import BrailRange
import BrailLate

/-!
# The height-zero shelf through index 16

Every such contact is the origin or the closing pivot. If the
closing pivot is the origin, the earlier ridge and late spur
have both been excluded by their odd-step upper approach.
-/
namespace LangtonsAnt.Pigment.Brail
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
open Davit
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem twelve (a : Bow s x) (h : weight (run s 12).pos=0) :
    (run s 12).pos.1=x := by
  have g := ridge a.toLaunch h
  rw [g.base.atP]
  rcases credit a.toDock with w|⟨w,_⟩|w
  · subst x;exact False.elim (early a g)
  · exact w.symm
  rw [g.tip.atP,Prod.mk.injEq] at w
  omega

theorem sixteen (a : Bow s x) (b : s.board (-3,3)=false)
    (h : weight (run s 16).pos=0) : (run s 16).pos.1=x := by
  rcases credit a.toDock with w|⟨_,g⟩|w
  · subst x
    have c := a.fall (i:=16) (by decide)
    have v := west (i:=16) a.lamps.retreat.1 (by decide)
    have r := Mast.clock s 16
    have p : s.pos=(0,0) := a.lamps.zero.atP
    have d : s.dir=.east := a.lamps.zero.face
    unfold Mast.tick at r
    rw [p,d,show tax .east=1 by rfl] at r
    have y : 0≤tax (run s 16).dir ∧ tax (run s 16).dir≤1 := by unfold tax;split <;> omega
    simp only at v r
    unfold weight at h
    by_cases k : (run s 16).pos.1=0
    · exact k
    exact False.elim (late a b (by apply Prod.ext <;> simp only <;> omega))
  · rw [g.tip.atP] at h;exact False.elim (absurd h (by decide))
  rw [w]

theorem short (a : Bow s x) (b : s.board (-3,3)=false)
    (g : i≤16) (h : weight (run s i).pos=0) :
    (run s i).pos.1=x ∨ (run s i).pos.1=0 := by
  by_cases v : i=0
  · rw [v,a.lamps.zero.atP];exact .inr rfl
  by_cases k : i<12
  · have p := Mast.fresh12 a.lamps i (by omega) k;omega
  have m := clock a.toLaunch h
  rcases (show i=12 ∨ i=14 ∨ i=16 by omega) with rfl|rfl|rfl
  · exact .inl (twelve a h)
  · exact False.elim (peak a.toDock b h)
  exact .inl (sixteen a b h)

#print axioms twelve
#print axioms sixteen
#print axioms short
end LangtonsAnt.Pigment.Brail
