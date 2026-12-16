import DavitDock

/-!
# Reverse obligations of a putative two-visit target

The last two visits would require turning north from (x−2,−x)
at step 20. Thus step 19 already lies three columns behind the
closing pivot, and the forced read at step 20 is black.
-/
namespace LangtonsAnt.Pigment.Davit
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

structure Return (s : State) (x : Int) : Prop where
  way : (run s 19).pos=(x-3,-x)
  rise : Pin s 20 (x-2,-x) .east
  ink : (run s 20).board (x-2,-x)=true

theorem back (m : p=place r o (x+1,1-x))
    (e : Fresh (normalize r p s) (t+19+4))
    (v : histogram (normalize r p s) (t+19+4) 2=2) : Return (viewed s t r o) x := by
  have a := Wake.last e v
  have b : (run (normalize r p s) (t+19)).pos=(-4,-1) :=
    Spar.prior (s:=normalize r p s) (i:=t+19) (x:=-3) (y:=-1) ⟨a.base,a.face⟩
  have p₁ : (run (viewed s t r o) 19).pos=(x-3,-x) := by
    rw [localize m b rfl]
    apply Prod.ext <;> simp only [addPoint] <;> omega
  have p₂ : (run (viewed s t r o) 20).pos=(x-2,-x) := by
    rw [localize (t:=t) (j:=20) m a.base rfl]
    apply Prod.ext <;> simp only [addPoint] <;> omega
  have p₃ : (run (viewed s t r o) 21).pos=(x-2,-x+1) := by
    rw [localize (t:=t) (j:=21) m a.low rfl]
    apply Prod.ext <;> simp only [addPoint] <;> omega
  have right : Pin (viewed s t r o) 20 (x-2,-x) .east :=
    Yard.incoming (j:=19) p₁ p₂ (by apply Prod.ext <;> simp only [move] <;> omega)
  have u : Pin (viewed s t r o) 21 (x-2,-x+1) .north :=
    Yard.incoming (j:=20) p₂ p₃ rfl
  have h := turn_into (viewed s t r o) 20
  rw [right.face,show 20+1=21 by rfl,u.face,readColor,p₂] at h
  have k : ∀ i, turn i .east=.north → i=true := by intro i;cases i <;> decide
  exact ⟨p₁,right,k _ h⟩

#print axioms back
end LangtonsAnt.Pigment.Davit
