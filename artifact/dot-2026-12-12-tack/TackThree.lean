import TackGap

/-!
# Two visits before the compulsory third-last one

A next record's Q₂ is queried at u−3. Two distinct earlier visits
to it force that record to be ready for the long sweep or to
already supply an INLET witness.
-/
namespace LangtonsAnt.Pigment.Tack
open Inlet Palette Sluice
open Buoy (place)
set_option maxHeartbeats 780000
variable {s : State} {f : FiniteState} {r : Direction} {o p : Point} {i j k u : Nat}

theorem mono (s : State) (p : Point) (h : i≤j) : count s p i≤count s p j := by
  obtain ⟨w,rfl⟩ := Nat.le.dest h
  induction w with
  | zero => exact Nat.le_refl _
  | succ w ih => rw [←Nat.add_assoc,count_next];omega

theorem increase (z : (run s i).pos=p) (l : i<j) : count s p i<count s p j := by
  have a := mono s p (show i+1≤j by omega)
  rw [count_next,hit,ite_eq_left z] at a
  omega

theorem High.three (z : High f u r o) (a : i<j) (h : j+3<u)
    (x : (run f.toState i).pos=place r o (-2,-1))
    (y : (run f.toState j).pos=place r o (-2,-1)) :
    Ready f.toState u r o ∨ Seen f.toState u r o := by
  have p := (exact_test z.site z.high).1
  obtain ⟨n,rfl,e⟩ := fresh z.site z.high
  rw [Ready,←p,normalized]
  have x₁ : (run (normalize r o f.toState) i).pos=Q 2 := (here ..).mp x
  have x₂ : (run (normalize r o f.toState) j).pos=Q 2 := (here ..).mp y
  have x₃ : (run (normalize r o f.toState) n).pos=Q 2 := e.back_three.1
  have v₁ := increase x₁ a
  have v₂ := increase (j:=n) x₂ (by omega)
  have v₃ := increase (j:=n+3) x₃ (by omega)
  have l := e.list
  unfold histogram
  omega

#print axioms mono
#print axioms increase
#print axioms High.three
end LangtonsAnt.Pigment.Tack
