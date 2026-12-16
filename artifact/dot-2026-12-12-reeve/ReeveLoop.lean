import ReeveLift

/-!
# A second central turn four updates later cannot be white

A north approach from an east predecessor consumes the lower
black cell. Turning west at the upper black cell leaves too
little horizontal freedom to return with the opposite heading
at the lower cell. Its new white color prevents the climb.
-/
namespace LangtonsAnt.Pigment.Reeve
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem loop (e : tax (run s (i+1)).dir=1)
    (above : (run s (i+1)).pos≠(-2,2))
    (right : (run s i).pos≠(-1,0))
    (h : (run s (i+2)).pos=(-2,1))
    (b : (run s (i+2)).board (-2,1)=true)
    (x : Pin s (i+7) (-1,1) .east)
    (w : (run s (i+6)).board (-2,1)=false) : False := by
  obtain ⟨a,p,c⟩ := lift (x:=-2) (y:=0) e above right h
  have k : Pin s (i+3) (-3,1) .west := a.next b
  have n := Wake.travel (run s (i+3)) 1
  rw [←run_add,show i+3+1=i+4 by rfl,k.atP,k.face,show tax .west=1 by rfl] at n
  have m := Boom.bit (run s (i+4)).dir
  simp only at n
  have u : (run s (i+5)).pos=(-2,0) := (Spar.lower (i:=i+5) x w).1
  have v : (run s (i+5)).board (-2,0)=false := by
    refine (Spar.carry (k:=i+2) (by omega) u ?_).trans (p.toggle c)
    intro j l q;omega
  exact Spar.noWhite (i:=i+4) x (by omega) w v

theorem forbid (e : tax (run s (i+1)).dir=1)
    (above : (run s (i+1)).pos≠(-2,2))
    (right : (run s i).pos≠(-1,0))
    (b : (run s k).board (-2,1)=true)
    (l : k≤i+2) (m : ∀ j, k≤j → j+2≤i → (run s j).pos≠(-2,1))
    (x : Pin s (i+7) (-1,1) .east)
    (w : (run s (i+6)).board (-2,1)=false) : False := by
  by_cases h : (run s (i+2)).pos=(-2,1)
  · exact loop e above right h ((Spar.carry l h (fun _ n a => m _ n (by omega))).trans b) x w
  have p : (run s (i+6)).pos=(-2,1) := Spar.prior (i:=i+6) x
  have v : (run s (i+6)).board (-2,1)=true := by
    refine (Spar.carry (k:=k) (by omega) p ?_).trans b
    intro j n a g
    have d := Mast.equal (g.trans p.symm)
    by_cases u : j+2≤i
    · exact m _ n u g
    exact h (by rw [←show j=i+2 by omega];exact g)
  exact Bool.noConfusion (w.symm.trans v)

#print axioms loop
#print axioms forbid
end LangtonsAnt.Pigment.Reeve
