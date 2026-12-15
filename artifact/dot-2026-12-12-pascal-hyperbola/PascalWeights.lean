import ConeQuarter

/-!
# Positive integer weights on a northeast grid

A shifted Pascal coefficient makes the two normalized outgoing ratios
sum to one. An additional orientation-dependent multiplier pays two
for a turn and one for a straight continuation.
-/

namespace LangtonsAnt.RangePower.Pascal

def paths : Nat → Nat → Nat
  | 0,_ => 1
  | _+1,0 => 1
  | x+1,y+1 => paths x (y+1) + paths (x+1) y

theorem zero_right (x : Nat) : paths x 0 = 1 := by cases x <;> rw [paths]

theorem symmetry (x y : Nat) : paths x y = paths y x := by
  induction x generalizing y with
  | zero => rw [paths,zero_right]
  | succ x ih =>
    induction y with
    | zero => rw [zero_right,paths]
    | succ y ih' =>
      conv => rhs;rw [paths]
      rw [paths,ih,ih',Nat.add_comm]

theorem advance (x y : Nat) : (x+1)*paths (x+1) y = (x+y+1)*paths x y := by
  cases y with
  | zero => rw [zero_right,zero_right,Nat.add_zero]
  | succ y =>
    have hh := advance y x
    rw [symmetry (y+1),symmetry y,Nat.add_comm y x] at hh
    rw [paths,Nat.mul_add,advance x y,←hh,←Nat.add_mul]
    congr 1;omega
termination_by x+y

theorem project (x y : Nat) : (y+1)*paths x (y+1) = (x+y+1)*paths x y := by
  rw [symmetry x (y+1),advance,symmetry y,Nat.add_comm y x]

def exp (a : Bool) (x y : Nat) :=
  if a then min (2*x) (2*y+1) else min (2*y) (2*x+1)

def core (x y : Nat) := (x+y+1)*paths x y

def weight (a : Bool) (x y : Nat) := core x y * 2^exp a x y

def stepX (a : Bool) := if a then 1 else 2
def stepY (a : Bool) := if a then 2 else 1

theorem east (a : Bool) (x y : Nat) :
    (x+y+2)*weight a x y*stepX a ≤ (x+1)*weight true (x+1) y := by
  have hm : (x+1)*core (x+1) y = (x+y+2)*core x y := by
    rw [core,core,Nat.mul_left_comm,advance,show x+1+y+1=x+y+2 by omega]
  rw [weight,weight,←Nat.mul_assoc (x+1),hm,←Nat.mul_assoc (x+y+2),Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  cases a
  · change _*2 ≤ _
    rw [←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by simp [exp];omega)
  · change _*1 ≤ _
    rw [Nat.mul_one]
    exact Nat.pow_le_pow_right (by decide) (by simp [exp];omega)

theorem north (a : Bool) (x y : Nat) :
    (x+y+2)*weight a x y*stepY a ≤ (y+1)*weight false x (y+1) := by
  have hm : (y+1)*core x (y+1) = (x+y+2)*core x y := by
    rw [core,core,Nat.mul_left_comm,project,show x+(y+1)+1=x+y+2 by omega]
  rw [weight,weight,←Nat.mul_assoc (y+1),hm,←Nat.mul_assoc (x+y+2),Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  cases a
  · change _*1 ≤ _
    rw [Nat.mul_one]
    exact Nat.pow_le_pow_right (by decide) (by simp [exp];omega)
  · change _*2 ≤ _
    rw [←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by simp [exp];omega)

theorem weighted {x y b c d U : Nat} {a : Bool}
    (hf : b ≤ stepX a*c+stepY a*d)
    (he : weight true (x+1) y*c ≤ U) (hn : weight false x (y+1)*d ≤ U) :
    weight a x y*b ≤ U := by
  have hh := Nat.le_trans (Nat.mul_le_mul_right c (east a x y))
    (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ he)
  have hg := Nat.le_trans (Nat.mul_le_mul_right d (north a x y))
    (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ hn)
  rw [Nat.mul_assoc _ (stepX a)] at hh
  rw [Nat.mul_assoc _ (stepY a)] at hg
  have hs := Nat.add_le_add hh hg
  rw [←Nat.mul_add,←Nat.add_mul,show x+1+(y+1)=x+y+2 by omega] at hs
  apply Nat.le_of_mul_le_mul_left _ (show 0<x+y+2 by omega)
  rw [←Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hf) hs

end LangtonsAnt.RangePower.Pascal
