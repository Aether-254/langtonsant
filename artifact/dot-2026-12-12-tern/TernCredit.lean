import RudderNext

/-!
# A three-pivot timing obstruction

A putative next record before index 34 needs an earlier visit to
its pivot before index 26, and a second visit before index 32.
The two coordinates travel at most one step every two updates,
with a one-step correction for the current heading.
-/
namespace LangtonsAnt.Pigment.Tern
open Inlet Tack
open Wake (tax)
set_option maxHeartbeats 760000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {t u k j : Nat}

def Perch (q : Point) := q=(0,0) ∨ q=(-1,1) ∨ q=(-2,2)
def Trace (s : State) (k : Nat) :=
  ∀ i<k, weight (run s i).pos=0 → Perch (run s i).pos

instance (q : Point) : Decidable (Perch q) :=
  inferInstanceAs (Decidable (q=(0,0) ∨ q=(-1,1) ∨ q=(-2,2)))

theorem Trace.walk (a : Trace s j) (x : (run s j).pos=q)
    (v : weight q+k≤(j:Int)) : Trace s k := by
  intro i l h
  by_cases b : i<j
  · exact a i b h
  have g := rising (run s j) (i-j)
  rw [←run_add,show j+(i-j)=i by omega,x] at g
  omega

theorem Trace.touch (a : Trace s j) (x : (run s j).pos=q)
    (v : Perch q) : Trace s (j+1) := by
  intro i l h
  by_cases b : i<j
  · exact a i b h
  rw [show i=j by omega,x]
  exact v

theorem climb (s : State) (j : Nat) :
    2*(run s j).pos.2+tax (run s j).dir≤2*s.pos.2+tax s.dir+j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [←move_into s j,←turn_into s j]
    cases d : (run s j).dir <;> rw [d] at ih <;> cases readColor s j <;>
      simp only [move,turn,Direction.right,Direction.left,tax,Direction.horizontal,
        Bool.false_eq_true,↓reduceIte] at ih ⊢ <;> omega

def Far (k : Nat) (q : Point) (d : Direction) :=
  (2*q.1-tax d+33≤k ∨ 2*q.2+tax d+32≤k) ∧
  (2*q.1-tax d+35≤k ∨ 2*q.2+tax d+30≤k) ∧
  (2*q.1-tax d+37≤k ∨ 2*q.2+tax d+28≤k)

instance (k : Nat) (q : Point) (d : Direction) : Decidable (Far k q d) :=
  inferInstanceAs (Decidable ((2*q.1-tax d+33≤k ∨ 2*q.2+tax d+32≤k) ∧
    (2*q.1-tax d+35≤k ∨ 2*q.2+tax d+30≤k) ∧
    (2*q.1-tax d+37≤k ∨ 2*q.2+tax d+28≤k)))

theorem Far.miss (a : Far k q d) (x : Pin s k q d) (l : k≤j) (m : j<32) :
    ¬Perch (run s j).pos := by
  have u := Wake.travel (run s k) (j-k)
  have v := climb (run s k) (j-k)
  rw [←run_add,show k+(j-k)=j by omega,x.atP,x.face] at u v
  have g : 0≤tax (run s j).dir ∧ tax (run s j).dir≤1 := by unfold tax;split <;> omega
  rintro (z|z|z) <;> rw [z] at u v <;> simp only at u v
  · have x := a.1;omega
  · have x := a.2.1;omega
  have x := a.2.2;omega

#print axioms Trace.walk
#print axioms Trace.touch
#print axioms climb
#print axioms Far.miss
end LangtonsAnt.Pigment.Tern
