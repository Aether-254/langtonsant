import RudderNext

/-!
# Short waits cannot overlap

An allowance d is spent only on a terminal short gap. On extending
the train past that gap the very next wait pays the entire debt.
The rate c counts updates per two levels, not per unit level.
-/
namespace LangtonsAnt.Pigment.Skate
open Inlet Sluice Tack Palette
set_option maxHeartbeats 810000
variable {f : FiniteState} {r : Direction} {o p q : Point}
  {K c d t u v : Nat}

structure Rule (f : FiniteState) (K c d : Nat) : Prop where
  high : 2*(radius f:Int)+3≤K
  short : c≤22
  enough : c+d≤28
  floor : ∀ {r t u o p}, (K:Int)<Bight.level r o → Span f r t u o p → t+c≤u+d

theorem uniform (f : FiniteState) : Rule f (2*radius f+3) 19 9 := by
  refine ⟨by omega,by decide,by decide,?_⟩
  intro r t u o p _ z
  rcases Wake.roster z with ⟨_,x,_⟩|⟨_,_,x,_⟩|⟨_,_,x,_⟩|⟨_,x⟩ <;> omega

theorem cost (z : Span f r t u o p) (b : ¬Sill.Vacant f.toState u r p) :
    t+20≤u := by
  by_cases h : u<t+22
  · have a := (Rudder.footprint z h).2.2.2
    exact Nat.le_of_not_lt fun l => b (a.mpr (by omega))
  omega

theorem obstruction (a : ¬Quay.Direct f 2) : ∃ K, Rule f K 22 2 := by
  obtain ⟨k,h⟩ := Sluice.failure a
  refine ⟨k+2*radius f+3,by omega,by decide,by decide,?_⟩
  intro r t u o p b z
  have l := z.rise
  have w := (h u r p (by omega) z.last).disabled
  have m := cost z (fun x => w ((open_iff z.last z.high.high).mpr (.inr x)))
  omega

theorem Rule.pair (a : Rule f K c d) (b : (K:Int)<Bight.level r o)
    (z : Span f r t u o p) (w : Span f r u v p q) (l : u<t+c) :
    u+28≤v ∧ ¬v<u+c ∧ t+2*c≤v := by
  have x := a.short
  have y := a.enough
  have i := a.floor b z
  have j := Rudder.next z (by omega) w
  omega

#print axioms uniform
#print axioms cost
#print axioms obstruction
#print axioms Rule.pair
end LangtonsAnt.Pigment.Skate
