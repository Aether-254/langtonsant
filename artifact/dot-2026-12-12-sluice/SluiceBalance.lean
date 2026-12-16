import SluiceFlow

/-!
# Exact row balance

The upper count omits the second pivot. The lower count and
black bit are taken just before the record read. The only
exceptional index is 2.
-/
namespace LangtonsAnt.Pigment.Sluice
open Inlet
set_option maxHeartbeats 840000
variable {s : State} {n k j t : Nat} {i : Int} {p : Point}

def single (i : Int) := if i=2 then 1 else 0

theorem bit_bound (s : State) (p : Point) (j : Nat) : bit s p j≤1 := by
  unfold bit;split <;> omega

theorem Acount (e : Arrival s (n+3)) (l : k≤n+1) (i : Int) :
    count s (A i) k=bit s (A i) k := by
  induction k with
  | zero => simp [count,bit,e.clean (A i) (by rw [layer];omega)]
  | succ k ih =>
    by_cases h : (run s k).pos=A i
    · have y := e.two (i:=k) (by omega) (by rw [h,layer])
      have q : (run s k).board (A i)=false := by rwa [readColor,h] at y
      rw [count_next,ih (by omega),bit,bit,self_read h,y,q,hit,ite_eq_left h]
      rfl
    rw [(untouched h).1,(untouched h).2]
    exact ih (by omega)

theorem pivot_hit (e : Arrival s (n+3)) (i : Int) :
    hit s (A (i-1)) (n+1)=single i := by
  have a : (-1,-1)=A (i-1) ↔ i=2 := by simp only [A,Prod.mk.injEq];omega
  simp only [hit,e.back_two.1,a,single]

theorem close (e : Arrival s (n+3)) (i : Int) :
    count s (Q i) (n+3)=count s (Q i) (n+1) ∧
    bit s (Q i) (n+3)=bit s (Q i) (n+1) := by
  have a : (run s (n+1)).pos≠Q i := by
    rw [e.back_two.1];intro h
    have d := congrArg weight h;rw [lower,show weight (-1,-1)= -2 by rfl] at d;omega
  have b : (run s (n+2)).pos≠Q i := by
    rw [e.back_one.1];intro h
    have d := congrArg weight h;rw [lower,show weight (-1,0)= -1 by rfl] at d;omega
  exact ⟨(untouched b).1.trans (untouched a).1,(untouched b).2.trans (untouched a).2⟩

theorem Fresh.balance (e : Fresh s n) (i : Int) :
    count s (Q i) (n+3) + bit s (Q i) (n+3) + 4*Sluice.debit s i n =
      2*(count s (A i) (n+1)+count s (A (i-1)) (n+1)+single i) := by
  have a : (run s n).pos≠A i := by
    rw [e.back_three.1];intro h
    have d := congrArg weight h;rw [layer,show weight (-2,-1)= -3 by rfl] at d;omega
  obtain ⟨q,b⟩ := close e.toArrival i
  have d : settle s i n n=Sluice.debit s i n := by simp [settle,Sluice.debit]
  have v := e.partial_sum (Nat.le_refl _) i
  rw [d,count_next s (A (i-1)) (n+1),pivot_hit e.toArrival] at v
  rw [q,b,(untouched a).1]
  omega

theorem Fresh.upper (e : Fresh s n) (i : Int) : count s (A i) (n+1)≤1 :=
  by rw [Acount e.toArrival (Nat.le_refl _) i];exact bit_bound ..

theorem Fresh.off (e : Fresh s n) (h : i≠2) :
    count s (Q i) (n+3)+bit s (Q i) (n+3)=
      2*(count s (A i) (n+1)+count s (A (i-1)) (n+1)) := by
  simpa only [single,Sluice.debit,h,false_and,ite_false,Nat.mul_zero,Nat.add_zero]
    using e.balance i

theorem Fresh.hole (e : Fresh s n) (h : i≠2) :
    count s (Q i) (n+3)=0 ↔
      count s (A i) (n+1)=0 ∧ count s (A (i-1)) (n+1)=0 := by
  have a := e.off h
  have u := bit_bound s (Q i) (n+3)
  omega

theorem Fresh.bound (e : Fresh s n) (h : i≠2) :
    count s (Q i) (n+3)≤4 := by
  have a := e.off h
  have u := e.upper i
  have v := e.upper (i-1)
  omega

#print axioms Acount
#print axioms pivot_hit
#print axioms close
#print axioms Fresh.balance
#print axioms Fresh.upper
#print axioms Fresh.off
#print axioms Fresh.hole
#print axioms Fresh.bound
end LangtonsAnt.Pigment.Sluice
