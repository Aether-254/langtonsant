import TackPotential

/-!
# Consecutive blocks in one fixed chart

Train s r t o u p d goes from record (t,o) to record (u,p),
paying total downward Y variation d. Each step increases H by two.
There is no bound on block length or individual displacements.
-/
namespace LangtonsAnt.Pigment.Tack
open Inlet Palette
set_option maxHeartbeats 840000
variable {s : State} {f : FiniteState} {r : Direction} {o p q : Point}
  {t u j d k N R : Nat}

inductive Train (s : State) (r : Direction) (t : Nat) (o : Point) :
    Nat → Point → Nat → Prop where
  | start : Record s t r o → Train s r t o t o 0
  | step {j : Nat} {p : Point} {u : Nat} {q : Point} {k : Nat} : Train s r t o j p k → Record s u r q →
      Bight.level r q=Bight.level r p+2 → Train s r t o u q (k+debt r p q)

theorem Train.ends (a : Train s r t o u p d) :
    Record s t r o ∧ Record s u r p ∧ Bight.level r o≤Bight.level r p := by
  induction a with
  | start z => exact ⟨z,z,Int.le_refl _⟩
  | step _ z h ih => exact ⟨ih.1,z,by have w := ih.2.2;omega⟩

theorem Train.append (a : Train s r t o u p d) (b : Train s r u p j q k) :
    Train s r t o j q (d+k) := by
  induction b with
  | start => exact a
  | step _ z h ih => rw [←Nat.add_assoc];exact .step ih z h

theorem Train.rise (a : Train s r t o u p d) (z : Record s j r q)
    (h : Bight.level r q=Bight.level r p+2) (b : Y r p≤Y r q) :
    Train s r t o j q d := by
  have x : debt r p q=0 := by unfold debt;omega
  simpa only [x,Nat.add_zero] using a.step z h

def Window (s : State) (r : Direction) (o p : Point) :=
  ∃ j q, Bight.level r o<Bight.level r q ∧ Bight.level r q≤Bight.level r p ∧
    Record s j r q ∧ Seen s j r q

theorem Train.dichotomy (a : Train f.toState r t o u p d)
    (b : 2*(radius f:Int)+3<Bight.level r o) :
    Window f.toState r o p ∨
    energy f.toState u r p≤energy f.toState t r o + 4*(d:Int) := by
  induction a with
  | start => exact .inr (by omega)
  | @step j p u q k prev z h ih =>
    rcases ih with ⟨i,v,w,l,y,m⟩|l
    · exact .inl ⟨i,v,w,by omega,y,m⟩
    have lower := prev.ends.2.2
    by_cases g : Seen f.toState u r q
    · exact .inl ⟨u,q,by omega,Int.le_refl _,z,g⟩
    have e : Span f r j u p q := ⟨⟨prev.ends.2.1,by omega⟩,z,h⟩
    have x := e.potential g
    exact .inr (by omega)

theorem Train.opening (a : Train f.toState r t o u p d)
    (b : 2*(radius f:Int)+3<Bight.level r o)
    (x : X r o+4*(d:Int)+2≤X r p) : Window f.toState r o p := by
  rcases a.dichotomy b with e|e
  · exact e
  have k := energy_bounds f.toState t r o
  have l := energy_bounds f.toState u r p
  omega

theorem Train.install (a : Train f.toState r t o u p d)
    (b : 2*(radius f:Int)+3<Bight.level r o) (x : X r o+4*(d:Int)+2≤X r p)
    (n : N≤t+8) (c : 2*(R:Int)≤Bight.level r o) :
    ∃ j q, t<j ∧ j≤u ∧ Record f.toState j r q ∧
      Dock.Extension f (Bight.add f r q) N R 2 := by
  obtain ⟨j,q,h,v,z,w⟩ := a.opening b x
  have y := Cairn.earlier a.ends.1 z h
  have m : j≤u := by
    apply Nat.le_of_not_gt
    intro e
    have l := z.past u e
    rw [a.ends.2.1.endAt] at l
    omega
  exact ⟨j,q,y,m,z,z.install (by omega) w (by omega) (by omega)⟩

#print axioms Train.ends
#print axioms Train.append
#print axioms Train.rise
#print axioms Train.dichotomy
#print axioms Train.opening
#print axioms Train.install
end LangtonsAnt.Pigment.Tack
