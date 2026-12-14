import FrameCycle
import PigmentBoard

/-!
# Phase alignment and the preceding northeast marker

The actual positions of a standard tail, after a rotation, are
translates of the normalized phase-seven trace. In the coordinate
frame of a complete later block the previous phase 41 is at (5,4).
-/
namespace LangtonsAnt.Pigment.Frame
open Palette TwoCellDiagonal
set_option maxHeartbeats 0
variable {s : State} {T n : Nat} {a b : Int}

def Trail (s : State) (T : Nat) (a b : Int) : Prop :=
  ∀ i : Nat, (run s (T+i)).pos=addPoint (a,b) (wordPos stdHighwaySE i)

theorem align (h : EventuallyStandard s) :
    ∃ r : Direction, ∃ T a b, Trail (rotateState r s) T a b := by
  obtain ⟨U,v,_,hh⟩ := h
  let t := run s (U+7)
  let r := inverseRotation t.dir
  let u := normalize t.dir t.pos t
  let c := rotatePoint r (negPoint t.pos)
  have h0 : u.pos=(0,0) := by
    change rotatePoint r (addPoint (negPoint t.pos) t.pos)=(0,0)
    have hz : addPoint (negPoint t.pos) t.pos=(0,0) := by
      apply Prod.ext <;> simp only [addPoint,negPoint] <;> omega
    rw [hz,rotatePoint_zero]
  have hd : u.dir=.north := by
    change rotateDir (inverseRotation t.dir) t.dir=.north
    simpa only [rotateDir_north] using rotateDir_inverse t.dir .north
  have hr : readColor u=stdHighwaySE := by
    funext i
    rw [show readColor u i=readColor t i from normalize_readColor _ _ _ _]
    have he := hh.2 (7+i)
    simp only [standardColor_eq_certifiedColor] at he
    change readColor (run s (U+7)) i=_
    unfold readColor at he ⊢
    rw [←run_add,Nat.add_assoc]
    simpa [stdHighwaySE,repeatWord,certifiedColor,Nat.add_comm] using he
  refine ⟨r,U+7,-c.1,-c.2,?_⟩
  intro i
  have e : wordPos stdHighwaySE i=(run u i).pos := by
    rw [←hr]
    exact wordPos_reads h0 hd i
  rw [e,show u=normalize t.dir t.pos t by rfl,normalize_run,rotate_run,
    run_add s (U+7)]
  change rotatePoint r (run t i).pos =
    addPoint (-c.1,-c.2) (rotatePoint r (addPoint (negPoint t.pos) (run t i).pos))
  rw [rotatePoint_add]
  unfold c
  apply Prod.ext <;> simp only [addPoint] <;> omega

theorem Trail.block (h : Trail s T a b) (i : Nat) (hi : T≤i) :
    (run s i).pos=addPoint
      (a+2*(((i-T)/104 : Nat):Int),b-2*(((i-T)/104 : Nat):Int))
      (wordPos stdHighwaySE ((i-T)%104)) := by
  have hw : repeatWord 104 stdHighwaySE=stdHighwaySE := by
    funext m
    unfold stdHighwaySE repeatWord certifiedColor
    simp only [Nat.add_mod,Nat.mod_mod]
  have e := repeatWord_position stdHighwaySE_consistent.1 (i-T)
  rw [hw,stdHighwaySE_drift] at e
  have f := h (i-T)
  rw [show T+(i-T)=i by omega,e] at f
  rw [f]
  apply Prod.ext <;> simp only [addPoint,scalePoint] <;> omega

def Box (a b : Int) (p : Point) : Prop :=
  a≤p.1 ∧ p.1≤a+7 ∧ b-3≤p.2 ∧ p.2≤b+4 ∧
    a+b-1≤weight p ∧ weight p≤a+b+9 ∧ (p.1<a+5 ∨ p.2<b+4)

theorem Trail.box (h : Trail s T a b) (i : Nat) (hi : T≤i) :
    Box (a+2*(((i-T)/104 : Nat):Int)) (b-2*(((i-T)/104 : Nat):Int)) (run s i).pos := by
  have e := cycle.2 ⟨(i-T)%104,Nat.mod_lt _ (by decide)⟩
  rw [h.block i hi]
  simp only [Box,addPoint,weight] at e ⊢
  omega

theorem Trail.previous (h : Trail s T a b) (hn : T+104≤n) :
    ∃ i≤n, (run s i).pos =
      (a+2*(((n-T)/104 : Nat):Int)+5,b-2*(((n-T)/104 : Nat):Int)+4) := by
  let i := T+104*((n-T)/104-1)+41
  have le : T≤i := by unfold i;omega
  have phase : (i-T)%104=41 := by unfold i;omega
  have index : (i-T)/104+1=(n-T)/104 := by unfold i;omega
  refine ⟨i,by unfold i;omega,?_⟩
  rw [h.block i le,phase,cycle.1]
  apply Prod.ext <;> simp only [addPoint] <;> omega

#print axioms align
#print axioms Trail.box
#print axioms Trail.previous
end LangtonsAnt.Pigment.Frame
