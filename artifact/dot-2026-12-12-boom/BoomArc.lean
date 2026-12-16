import SparBounds
import SparWhite

/-!
# Rounding the remote inequalities at index 28

The mod-four coordinate clock leaves only an even first
coordinate at 28. In the nearest case x=−2, TERN's middle
inequality forces y≤−2. Both alternatives propagate.
-/
namespace LangtonsAnt.Pigment.Boom
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

structure Arc (s : State) : Prop where
  east : ∀ i, 28≤i → 2*(run s i).pos.1+32≤i
  split : ∀ i, 28≤i → 2*(run s i).pos.1+36≤i ∨ 2*(run s i).pos.2+31≤i

theorem bit (d : Direction) : 0≤tax d ∧ tax d≤1 := by unfold tax;split <;> omega

theorem cycle (a : Spar.Chart s) (i : Nat) :
    (2*(run s i).pos.1-tax (run s i).dir)%4=((i:Int)-1)%4 := by
  have h := Mast.clock s 20
  have v := Mast.clock s i
  unfold Mast.tick at h v
  rw [a.start.atP,a.start.face,show tax .west=1 by rfl] at h
  simp only at h
  omega

theorem even (a : Spar.Chart s) (l : i%2=0) : tax (run s i).dir=1 := by
  have v := cycle a i
  have g := bit (run s i).dir
  omega

theorem fork (a : Spar.Chart s) (g : Spar.Guard s) (b : Spar.Far s) :
    (run s 28).pos.1≤ -2 ∧ ((run s 28).pos.1≤ -4 ∨ (run s 28).pos.2≤ -2) := by
  have x := (g.pass 27 (by decide) (by decide)).1
  have y := Wake.travel (run s 27) 1
  rw [←run_add,show 27+1=28 by rfl] at y
  have h := bit (run s 27).dir
  have k := even (i:=28) a (by decide)
  have w := cycle a 28
  have v := (b 28 (by decide)).2.1
  omega

theorem arc (a : Spar.Chart s) (g : Spar.Guard s) (b : Spar.Far s) : Arc s := by
  obtain ⟨x,y⟩ := fork a g b
  have h := even (i:=28) a (by decide)
  have upper (i : Nat) (l : 28≤i) :
      2*(run s i).pos.1+28≤2*(run s 28).pos.1+i ∧
      2*(run s i).pos.2+27≤2*(run s 28).pos.2+i := by
    have m := Wake.travel (run s 28) (i-28)
    have u := Tern.climb (run s 28) (i-28)
    rw [←run_add,show 28+(i-28)=i by omega] at m u
    have v := bit (run s i).dir
    omega
  exact ⟨fun i l => by have q := upper i l;omega,fun i l => by have q := upper i l;omega⟩

#print axioms bit
#print axioms cycle
#print axioms even
#print axioms fork
#print axioms arc
end LangtonsAnt.Pigment.Boom
