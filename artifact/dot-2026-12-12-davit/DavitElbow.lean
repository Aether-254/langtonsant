import DavitRidge
import DavitReturn
import DavitDrift

/-!
# An early ridge blocks the two-visit return

At step 20 the lower site would be read black, hence at 16
it must have been white. A northern step to 17 then forces
a turn east, too far from the required predecessor at 19.
-/
namespace LangtonsAnt.Pigment.Davit
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem elbow (g : Ridge s) (a : Launch s) (w : s.board (-4,3)=false)
    (b : Return s (-2)) : False := by
  have x : (run s 16).board (-4,2)=false := by
    apply Bool.eq_false_iff.mpr
    intro y
    have p : (run s 20).pos=(-4,2) := b.rise.atP
    have m : (run s 20).board (-4,2)=false :=
      (Spar.carry (k:=17) (by decide) p (by intro i j k;omega)).trans (g.tip.toggle y)
    have n : (run s 20).board (-4,2)=true := b.ink
    exact Bool.noConfusion (m.symm.trans n)
  have p : Pin s 17 (-4,3) .north := g.tip.next x
  have q : Pin s 18 (-3,3) .east := p.next (g.white a w p.atP)
  have v := drift (run s 18) 1
  rw [←run_add,show 18+1=19 by rfl,b.way,q.atP,q.face,show tax .east=1 by rfl] at v
  have h : tax (run s 19).dir≤1 := by unfold tax;split <;> omega
  simp only at v;omega

theorem credit (a : Dock s x) :
    x=0 ∨ (x= -2 ∧ Ridge s) ∨ (run s 16).pos=(x,-x) := by
  obtain ⟨j,l,h⟩ := a.anchor.hit
  have y := Mast.equal h
  rw [a.atP] at h
  have w : weight (run s j).pos=0 := by rw [h];unfold weight;omega
  by_cases n : j=0
  · rw [n,a.lamps.zero.atP,Prod.mk.injEq] at h;exact .inl h.1.symm
  by_cases k : j<12
  · have v := Mast.fresh12 a.lamps j (by omega) k;omega
  rcases (show j=12 ∨ j=16 by omega) with rfl|rfl
  · have g := ridge a.toLaunch w
    rw [g.base.atP,Prod.mk.injEq] at h
    exact .inr (.inl ⟨h.1.symm,g⟩)
  exact .inr (.inr h)

#print axioms elbow
#print axioms credit
end LangtonsAnt.Pigment.Davit
