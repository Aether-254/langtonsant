import SluiceGate

/-!
# One local conservation law

All counts use half-open time intervals. The black post-visit
color and the term for an immediate south-to-east crossing keep
the equation exact even when the last visit reads white.
-/
namespace LangtonsAnt.Pigment.Sluice
open Inlet
set_option maxHeartbeats 830000
variable {s : State} {n k j : Nat} {p : Point} {i : Int}

def hit (s : State) (p : Point) (j : Nat) : Nat := if (run s j).pos=p then 1 else 0
def count (s : State) (p : Point) : Nat → Nat
  | 0 => 0
  | j+1 => count s p j + hit s p j
def bit (s : State) (p : Point) (j : Nat) : Nat := if (run s j).board p then 1 else 0
def cross (s : State) (i : Int) (k : Nat) : Nat :=
  if (run s k).pos=A i ∧ (run s (k+2)).pos=A (i-1) then 1 else 0
def settle (s : State) (i : Int) (n j : Nat) : Nat :=
  if j=n ∧ i=2 ∧ (run s n).dir=.south then 1 else 0

theorem count_next (s : State) (p : Point) (j : Nat) :
    count s p (j+1)=count s p j+hit s p j := rfl

theorem untouched (h : (run s j).pos≠p) :
    count s p (j+1)=count s p j ∧ bit s p (j+1)=bit s p j := by
  rw [count,hit,ite_eq_right h,Nat.add_zero,bit,bit,other (Ne.symm h)]
  exact ⟨rfl,rfl⟩

theorem flow (e : Arrival s (n+3)) (h : k+1≤n) (i : Int) :
    hit s (Q i) (k+1) + bit s (Q i) (k+2) + 4*cross s i k =
      bit s (Q i) (k+1) + 2*(hit s (A i) k + hit s (A (i-1)) (k+2)) := by
  have u := before (i:=i) e h
  have v := after (i:=i) e h
  by_cases x : (run s (k+1)).pos=Q i
  · have q : (run s (k+1)).board (Q i)=readColor s (k+1) := by rw [readColor,x]
    unfold bit
    rw [self_read x,q]
    simp only [hit,cross,u,v,x,true_and,eq_self,ite_true,←turn_into s (k+1)]
    rcases low_axis e x with d|d <;> rw [d] <;> cases readColor s (k+1) <;> decide
  have y : (run s k).pos≠A i := fun z => x (u.mp z).1
  have z : (run s (k+2)).pos≠A (i-1) := fun w => x (v.mp w).1
  rw [(untouched x).2]
  unfold hit cross
  rw [ite_eq_right x,ite_eq_right y,ite_eq_right z,ite_eq_right (fun p => y p.1)]
  omega

theorem Fresh.partial_sum (e : Fresh s n) (h : j≤n) (i : Int) :
    count s (Q i) (j+1) + bit s (Q i) (j+1) + 4*settle s i n j =
      2*(count s (A i) j + count s (A (i-1)) (j+2)) := by
  induction j with
  | zero =>
    have a := e.low
    have t := e.delay
    have u : (run s 0).pos≠Q i := by
      rw [run_zero];intro c;rw [c,lower] at a;omega
    have v : (run s 0).pos≠A (i-1) := by
      rw [run_zero];intro c;rw [c,layer] at a;omega
    have w : (run s 1).pos≠A (i-1) := by
      intro x
      have z := rising s 1
      rw [x,layer] at z;omega
    rw [(untouched u).1,(untouched u).2,(untouched w).1,(untouched v).1]
    simp [count,bit,e.clear,settle,show 0≠n by omega]
  | succ j ih =>
    have b := ih (by omega)
    have g := flow e.toArrival h i
    have x : cross s i j=settle s i n (j+1) := by
      simp only [cross,settle,e.debit (i:=i) h]
    have y : settle s i n j=0 := ite_eq_right (by intro v;omega)
    rw [x] at g
    rw [y] at b
    rw [count_next s (Q i) (j+1),count_next s (A i) j,count_next s (A (i-1)) (j+2)]
    rw [show j+1+1=j+2 by rfl]
    omega

#print axioms untouched
#print axioms flow
#print axioms Fresh.partial_sum
end LangtonsAnt.Pigment.Sluice
