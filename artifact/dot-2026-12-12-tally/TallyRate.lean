import ParallaxData

/-!
# Read and motion budgets with *both* support bounds

For caps ≥12 the cost is 52 per unit of radius, corrected by
two explicit parity tables. Each table takes the lesser of a
geometric limit and a count limit. Their monotonicity permits
charging a phase of cost m to the first cap with slack, m+1.
-/
namespace LangtonsAnt.Pigment.Tally
set_option maxHeartbeats 0
variable {R C r c : Nat}

def even (R C : Nat) : Int :=
  min (if R≤4 then 6 else 81)
    (if C≤12 then -4 else if C≤13 then 1 else if C≤15 then 6 else if C≤16 then 21 else 81)

def odd (R C : Nat) : Int :=
  min (if R≤3 then (if C≤13 then -41 else -25) else if R≤5 then 47 else 71)
    (if C≤12 then -41 else if C≤19 then 47 else 71)

def toll (R C : Nat) : Nat :=
  if R≤2 ∨ C≤10 then 0
  else if C≤11 then (if R≤3 then 80 else 96)
  else (52*(R:Int)+(if R%2=0 then even R C else odd R C)).toNat

theorem even_mono (x : r≤R) (y : c≤C) : even r c≤even R C := by
  unfold even
  suffices a : (if c≤12 then (-4:Int) else if c≤13 then 1 else if c≤15 then 6 else if c≤16 then 21 else 81) ≤
      (if C≤12 then (-4:Int) else if C≤13 then 1 else if C≤15 then 6 else if C≤16 then 21 else 81) by
    have b : (if r≤4 then (6:Int) else 81)≤(if R≤4 then (6:Int) else 81) := by
      split <;> split <;> omega
    omega
  repeat' first | omega | split

theorem odd_mono (x : r≤R) (y : c≤C) : odd r c≤odd R C := by
  have a : (if r≤3 then (if c≤13 then (-41:Int) else -25) else if r≤5 then 47 else 71)≤
      (if R≤3 then (if C≤13 then (-41:Int) else -25) else if R≤5 then 47 else 71) := by
    repeat' first | omega | split
  have b : (if c≤12 then (-41:Int) else if c≤19 then 47 else 71)≤
      (if C≤12 then (-41:Int) else if C≤19 then 47 else 71) := by
    repeat' first | omega | split
  unfold odd
  omega

theorem even_low (R C : Nat) : -4≤even R C := by
  unfold even
  repeat' first | omega | split

theorem odd_low (R C : Nat) : -41≤odd R C := by
  unfold odd
  repeat' first | omega | split

theorem wide (a : 3≤R) (b : 12≤C) :
    toll R C=(52*(R:Int)+(if R%2=0 then even R C else odd R C)).toNat := by
  rw [toll,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem baseline (a : 3≤R) (b : 12≤C) : 115≤toll R C := by
  rw [wide a b]
  have e := even_low R C
  have o := odd_low R C
  split <;> omega

theorem roomy (a : 4≤R) (b : 12≤C) : 204≤toll R C := by
  rw [wide (by omega) b]
  have e := even_low R C
  have o := odd_low R C
  split <;> omega

theorem three (b : 14≤C) : toll 3 C=131 := by
  rw [wide (by decide) (by omega)]
  have a : odd 3 C = -25 := by
    unfold odd;repeat' first | omega | split
  rw [a];rfl

theorem tiny (h : R≤2 ∨ C≤10) : toll R C=0 := by rw [toll,ite_eq_left h]

theorem eleven (a : 3≤R) :
    toll R 11=if R≤3 then 80 else 96 := by
  rw [toll,ite_eq_right (by omega),ite_eq_left (by decide)]

#print axioms even_mono
#print axioms odd_mono
#print axioms baseline
#print axioms roomy
#print axioms three
#print axioms tiny
#print axioms eleven
end LangtonsAnt.Pigment.Tally
