import PrismLaw
import TilesChoose

/-!
# Exact finite partition identities

Each observation count n has one row per distinct compatible
n-bit read history. Its weight counts ways to complete the
unconsumed discovery slots, not possible placements on the plane.
-/
namespace LangtonsAnt.Pigment.Prism
open Tiles
set_option maxHeartbeats 0
variable {m n : Nat}

def fair (m r _ : Nat) := 2^(m-r)

def fixed (m C r d : Nat) := if d≤C then choose (m-r) (C-d) else 0

def bias (m a b r d : Nat) := a^(r-d)*b^d*(a+b)^(m-r)

theorem fair_law (m : Nat) : Law m (fair m) := by
  intro r d h _
  unfold fair
  rw [show m-r=m-(r+1)+1 by omega,Nat.pow_succ]
  omega

theorem fixed_law (m C : Nat) : Law m (fixed m C) := by
  intro r d h _
  unfold fixed
  by_cases u : d<C
  · rw [ite_eq_left (Nat.le_of_lt u),ite_eq_left (Nat.le_of_lt u),ite_eq_left (show d+1≤C from u),
      show C-d=C-(d+1)+1 by omega,show m-r=m-(r+1)+1 by omega,choose]
  by_cases b : d=C
  · subst d
    simp [choose]
  simp [show ¬d≤C by omega,show ¬d+1≤C by omega]

theorem white_term (m a b r d : Nat) (u : d≤r) :
    bias m a b (r+1) d=a^(r-d)*b^d*(a+b)^(m-(r+1))*a := by
  unfold bias
  rw [show r+1-d=r-d+1 by omega,Nat.pow_succ]
  ac_rfl

theorem black_term (m a b r d : Nat) :
    bias m a b (r+1) (d+1)=a^(r-d)*b^d*(a+b)^(m-(r+1))*b := by
  unfold bias
  rw [Nat.add_sub_add_right,Nat.pow_succ]
  ac_rfl

theorem bias_law (m a b : Nat) : Law m (bias m a b) := by
  intro r d h u
  rw [white_term _ _ _ _ _ u,black_term,←Nat.mul_add,bias,
    show m-r=m-(r+1)+1 by omega,Nat.pow_succ]
  ac_rfl

theorem fair_count (h : n≤m) :
    ((tree n).map fun xs => 2^(m-span xs)).sum=2^m :=
  conserve (fair_law m) h

theorem fixed_count (h : n≤m) (C : Nat) :
    ((tree n).map fun xs =>
      if dark xs≤C then choose (m-span xs) (C-dark xs) else 0).sum=choose m C := by
  have e := conserve (fixed_law m C) h
  simpa only [mass,atWord,fixed,Nat.zero_le,ite_true,Nat.sub_zero] using! e

theorem biased_count (h : n≤m) (a b : Nat) :
    ((tree n).map fun xs =>
      a^(span xs-dark xs)*b^(dark xs)*(a+b)^(m-span xs)).sum=(a+b)^m := by
  have e := conserve (bias_law m a b) h
  simpa only [mass,atWord,bias,Nat.sub_zero,Nat.pow_zero,Nat.one_mul] using! e

theorem kraft (n : Nat) :
    ((tree n).map fun xs => 2^(n-span xs)).sum=2^n :=
  fair_count (Nat.le_refl _)

theorem pascal (n C : Nat) :
    ((tree n).map fun xs =>
      if dark xs≤C then choose (n-span xs) (C-dark xs) else 0).sum=choose n C :=
  fixed_count (Nat.le_refl _) C

#print axioms fair_law
#print axioms fixed_law
#print axioms bias_law
#print axioms fair_count
#print axioms fixed_count
#print axioms biased_count
#print axioms kraft
#print axioms pascal
end LangtonsAnt.Pigment.Prism
