import GaffMirror

/-!
# No intervening visit to the black approach

At 35 a hit would turn west. The later pivot would force a
south departure and therefore a prior mark at 28 or 32.
The first option contradicts the low bend, and the second
would require matching exits from two south arrivals.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem Panel.shade (a : Panel s) (c : Quiet s) (z : Pin s 40 (-2,2) .east) :
    (run s 35).pos≠(-3,2) := by
  intro p
  obtain ⟨n,l⟩ := a.north35 c p
  have k := a.shadow35 p
  have d : Pin s 36 (-4,2) .west := n.next k
  have w : (run s 39).board (-3,2)=false :=
    (Spar.carry (k:=36) (by decide) (Spar.prior (i:=39) z)
      (by intro i b e;omega)).trans (n.toggle k)
  have m : (run s 38).pos=(-3,1) := (Spar.lower (i:=38) z w).1
  cases b : (run s 36).board (-4,2) with
  | false =>
    have x : Pin s 37 (-4,3) .north := d.next b
    have g := move_into s 37
    rw [x.atP,show 37+1=38 by rfl,m] at g
    cases u : (run s 38).dir <;> rw [u] at g <;> exact absurd g (by decide)
  | true =>
    have h : Pin s 37 (-4,1) .south := d.next b
    by_cases x : (run s 32).pos=(-4,2)
    · exact mirror ((a.east32 x).next (a.white32 x)) h l m
    have v : (run s 36).board (-4,2)=false := by
      refine (Spar.carry (k:=28) (by decide) d.atP ?_).trans
        ((a.reach.guard.pass.protect (by decide)).trans a.reach.chart.d)
      intro i j q e
      have f := Mast.equal (e.trans d.atP.symm)
      rcases (show i=28 ∨ i=32 by omega) with rfl|rfl
      · exact a.skew35 c (a.east28 e) p
      exact x e
    exact Bool.noConfusion (v.symm.trans b)

theorem Panel.dark39 (a : Panel s) (c : Quiet s) (z : Pin s 40 (-2,2) .east) :
    (run s 39).board (-3,2)=true := by
  have p : (run s 39).pos=(-3,2) := Spar.prior (i:=39) z
  refine (Spar.carry (k:=28) (by decide) p ?_).trans
    ((a.reach.guard.pass.protect (by decide)).trans a.reach.chart.c)
  intro i j q e
  have f := Mast.equal (e.trans p.symm)
  rcases (show i=31 ∨ i=35 by omega) with rfl|rfl
  · exact a.reach.up31 e
  exact a.shade c z e

#print axioms Panel.shade
#print axioms Panel.dark39
end LangtonsAnt.Pigment.Gaff
