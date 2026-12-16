import JibChart

/-!
# No consecutive 24s

The duration conclusion requires a second span in the same
chart. It is independent of the SILL decision.
-/
namespace LangtonsAnt.Pigment.Jib
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

theorem thirty (w : Span f r u v p q) (b₀ : Bare f.toState u r p) : u+30≤v := by
  have e : u+28≤v := by
    rcases Rudder.gaps w b₀.1 with ⟨_,b⟩|⟨x,_⟩|⟨x,_⟩
    · exact b
    · have y := b₀.2.1;omega
    have y := b₀.2.1;omega
  have r₁ := Mast.parity w
  apply Nat.le_of_not_gt
  intro c
  let s := viewed f.toState u r p
  have a := chart w.first b₀
  have b : v=u+26+2 := by omega
  have x : Pin s 26 (-1,1) .east :=
    (Spar.anchor w b).1.center a.trace (by decide) (by decide)
  have y : (run s 25).board (-2,1)=false :=
    Spar.middle (i:=24) w b (by decide) a.early x.atP
  have h : (run s 25).pos=(-2,1) := Spar.prior (i:=25) x
  have g : (run s 25).board (-2,1)=(run s 20).board (-2,1) := by
    apply Spar.carry (by decide) h
    intro i d m k
    have v := Wake.travel (run s 20) (i-20)
    have f : tax (run s i).dir≤1 := by unfold tax;split <;> omega
    have z₁ : Pin s 20 (-4,0) .west := a.start
    rw [←run_add,show 20+(i-20)=i by omega,k,z₁.atP,z₁.face,show tax .west=1 by rfl] at v
    simp only at v
    omega
  exact Bool.noConfusion (y.symm.trans (g.trans a.center))

theorem next (z : Span f r t u o p) (l : u≤t+24) (w : Span f r u v p q) : u+30≤v :=
  thirty w (bare z l)

theorem isolated (z : Span f r t u o p) (l : u=t+24) (w : Span f r u v p q) :
    v≠u+24 := by have h := next z (by omega) w;omega

#print axioms thirty
#print axioms next
#print axioms isolated
end LangtonsAnt.Pigment.Jib
