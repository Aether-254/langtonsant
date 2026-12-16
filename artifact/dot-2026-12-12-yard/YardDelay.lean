import TackSeries

/-!
# Diagonal passage lower bounds on an unedited suffix

Delay s n means no query at or above level 2 at any of the indices
0,...,n−1. The first index n is not included. This predicate does
not require that level 2 is ever attained.
-/
namespace LangtonsAnt.Pigment.Yard
open Inlet Tack Palette
open Buoy (place)
set_option maxHeartbeats 770000
variable {s : State} {f : FiniteState} {r : Direction} {o p q : Point}
  {j k t u : Nat}

def Delay (s : State) (n : Nat) := ∀ i<n, weight (run s i).pos<2

theorem start (s : State) : Delay s 0 := fun _ h => False.elim (by omega)

theorem Delay.walk (d : Delay s j) (x : (run s j).pos=p)
    (w : weight p+k≤(j:Int)+2) : Delay s k := by
  intro i h
  by_cases c : i<j
  · exact d i c
  have g := rising (run s j) (i-j)
  rw [←run_add,show j+(i-j)=i by omega,x] at g
  omega

theorem four (a : Four s) : Delay s 8 := by
  have b : Delay s 2 := (start s).walk a.zero.atP (by decide)
  have c : Delay s 4 := b.walk a.turns.2.1.atP (by decide)
  exact c.walk a.turns.2.2.2.atP (by decide)

theorem long (a : Sweep s) : Delay s 18 := by
  have b : Delay s 12 := (four a.toFour).walk a.rhythm.at8 (by decide)
  have c : Delay s 14 := b.walk a.rhythm.at12 (by decide)
  exact c.walk a.rhythm.at14 (by decide)

theorem wait_for (z : Span f r t u o p) (d : Delay (viewed f.toState t r o) k) :
    t+k≤u := by
  have b := z.eight
  apply Nat.le_of_not_gt
  intro h
  have w := d (u-t) (by omega)
  rw [viewed,←run_add,show t+(u-t)=u by omega] at w
  have q := Inlet.offset r o f.toState u
  rw [z.last.endAt,z.rise] at q
  omega

theorem finish (a : Record s t r o) (d : Delay (viewed s t r o) (k+1))
    (x : (run (viewed s t r o) k).pos=q)
    (y : (run (viewed s t r o) (k+1)).pos=p)
    (h : q=addPoint p (-1,0)) (w : weight p=2) :
    Record s (t+(k+1)) r (place r o p) := by
  refine ⟨step_back y,⟨t+k,by omega,(step_back x).trans (chain r o h)⟩,?_⟩
  intro i l
  rw [Bight.shifted,w]
  by_cases v : i<t
  · have e := a.past i v;omega
  have u := d (i-t) (by omega)
  rw [viewed,←run_add,show t+(i-t)=i by omega] at u
  rw [Inlet.offset r o s i]
  omega

#print axioms start
#print axioms Delay.walk
#print axioms four
#print axioms long
#print axioms wait_for
#print axioms finish
end LangtonsAnt.Pigment.Yard
