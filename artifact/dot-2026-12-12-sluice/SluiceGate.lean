import SluicePorts

/-!
# There is only one place to pay a double charge

An immediate south-to-east crossing implies a black read below.
Its first white read would have spent one of the same two upper
sites. Thus it can occur only just before the repeated pivot.
-/
namespace LangtonsAnt.Pigment.Sluice
open Inlet
set_option maxHeartbeats 790000
variable {s : State} {n k j l : Nat} {i : Int}

structure Fresh (s : State) (n : Nat) : Prop extends Arrival s (n+3) where
  low : weight s.pos< -3
  clear : ∀ i, s.board (Q i)=false

theorem Fresh.delay (e : Fresh s n) : 0<n := by
  have u := rising s (n+3)
  rw [e.origin,show weight (0,0)=0 by rfl] at u
  have a := e.low
  omega

theorem Fresh.once (e : Fresh s n) (x : (run s j).pos=A i) (y : (run s k).pos=A i)
    (v : j<k) (h : k≤n) : False := by
  have z := (e.ink (m:=k) (by omega) (layer i)).mpr ⟨j,v,x⟩
  have r := e.two (i:=k) (by omega) (by rw [y,layer])
  rw [readColor,y,z] at r
  contradiction

theorem Fresh.early (e : Fresh s n) (h : k+1<n)
    (a : (run s k).pos=A i) (b : (run s (k+2)).pos=A (i-1)) : False := by
  obtain ⟨p,w⟩ := (before e.toArrival (by omega)).mp a
  obtain ⟨_,d⟩ := (after e.toArrival (j:=k+1) (by omega)).mp b
  obtain ⟨j,x,l⟩ := exists_first_nat (fun j => (run s j).pos=Q i) ⟨k+1,p⟩
  have y : readColor s j=false := by
    rw [readColor,x,board_unchanged_of_avoids s (Q i) j l,e.clear]
  have z : j<k+1 := by
    have v : j≤k+1 := Nat.le_of_not_lt fun u => l (k+1) u p
    have u : j≠k+1 := by
      intro q
      rw [q] at y
      have r := turn_into s (k+1)
      rw [y,w,d] at r
      contradiction
    omega
  rcases low_axis e.toArrival x with r|r
  · have dir : (run s (j+1)).dir=.east := by rw [←turn_into,y,r];rfl
    have y' : (run s (j+1)).pos=A (i-1) :=
      (after e.toArrival (by omega)).mpr ⟨x,dir⟩
    exact e.once y' b (by omega) (by omega)
  cases j with
  | zero =>
    have c := e.low
    rw [run_zero] at x
    rw [x,lower] at c
    omega
  | succ j =>
    have y' : (run s j).pos=A i := (before e.toArrival (by omega)).mpr ⟨x,r⟩
    exact e.once y' a (by omega) (by omega)

def debit (s : State) (i : Int) (n : Nat) :=
  if i=2 ∧ (run s n).dir=.south then 1 else 0

theorem Fresh.debit (e : Fresh s n) (h : k+1≤n) :
    ((run s k).pos=A i ∧ (run s (k+2)).pos=A (i-1)) ↔
      (k+1=n ∧ i=2 ∧ (run s n).dir=.south) := by
  constructor
  · rintro ⟨a,b⟩
    have u : k+1=n := by
      have v : ¬k+1<n := fun l => e.early l a b
      omega
    obtain ⟨x,d⟩ := (before e.toArrival h).mp a
    rw [u,e.back_three.1] at x
    rw [u] at d
    exact ⟨u,(center i).mp x.symm,d⟩
  rintro ⟨rfl,rfl,d⟩
  exact ⟨(before e.toArrival h).mpr ⟨e.back_three.1,d⟩,e.back_two.1⟩

#print axioms Fresh.delay
#print axioms Fresh.once
#print axioms Fresh.early
#print axioms Fresh.debit
end LangtonsAnt.Pigment.Sluice
