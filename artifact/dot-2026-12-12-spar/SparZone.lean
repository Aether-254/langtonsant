import SparReceipt

/-!
# Keeping the five exterior cells out of the western retreat

A horizontal cap z and a two-axis corner cut protect the exterior
through steps [20,28). For a black first read we can keep the
stronger cap −3; the white branch needs a separate receipt.
-/
namespace LangtonsAnt.Pigment.Spar
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

variable {z : Int}

def Zone (z : Int) (p : Point) := p.1≤z ∧ (p.1≤ -5 ∨ p.2≤1)
instance (z : Int) (p : Point) : Decidable (Zone z p) :=
  inferInstanceAs (Decidable (p.1≤z ∧ (p.1≤ -5 ∨ p.2≤1)))

def Pass (s : State) (z : Int) (k : Nat) :=
  ∀ i, 20≤i → i<k → Zone z (run s i).pos

theorem beginPass (s : State) (z : Int) : Pass s z 20 := fun i h k => by omega

theorem Pass.step (a : Pass s z k) (x : Pin s k p d) (h : Zone z p) : Pass s z (k+1) := by
  intro i b l
  by_cases m : i<k
  · exact a i b m
  rw [show i=k by omega,x.atP]
  exact h

def Protected (k : Nat) (p : Point) (d : Direction) :=
  2*p.1-tax d+27+6≤k ∧ (2*p.1-tax d+27+10≤k ∨ 2*p.2+tax d+27-3≤k)

instance (k : Nat) (p : Point) (d : Direction) : Decidable (Protected k p d) :=
  inferInstanceAs (Decidable (2*p.1-tax d+27+6≤k ∧
    (2*p.1-tax d+27+10≤k ∨ 2*p.2+tax d+27-3≤k)))

theorem Pass.close (a : Pass s (-3) k) (x : Pin s k p d)
    (b : Protected k p d) : Pass s (-3) 28 := by
  intro i h l
  by_cases m : i<k
  · exact a i h m
  have u := Wake.travel (run s k) (i-k)
  have v := Tern.climb (run s k) (i-k)
  rw [←run_add,show k+(i-k)=i by omega,x.atP,x.face] at u v
  have g : 0≤tax (run s i).dir ∧ tax (run s i).dir≤1 := by unfold tax;split <;> omega
  unfold Zone
  unfold Protected at b
  omega

theorem Pass.protect (a : Pass s z 28) (m : ¬Zone z p) :
    (run s 28).board p=(run s 20).board p := by
  rw [show 28=20+8 by rfl,run_add,board_unchanged_of_avoids]
  intro i h b
  rw [←run_add] at b
  have x := a (20+i) (by omega) (by omega)
  rw [b] at x
  exact m x

#print axioms beginPass
#print axioms Pass.step
#print axioms Pass.close
#print axioms Pass.protect
end LangtonsAnt.Pigment.Spar
