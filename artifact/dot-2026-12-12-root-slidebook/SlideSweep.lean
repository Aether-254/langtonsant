import SlideMean

/-!
# Interpolation of sliding support sums

Rotate the assignment of right endpoints relative to fixed starts.
Giving the last window's rightmost query to each earlier window in
turn cannot increase the total distinct-site count. Repeating this
uncrossing move proves interpolation between any two window widths,
without an assumption on the board or the trajectory's speed.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Slide
open Mouth.Pocket.Ten (rangeSize)
noncomputable section

variable {d z : Nat}

theorem load_zero (s : State) (L : Nat) : load s L 0=0 := rfl

theorem load_succ (s : State) (L n : Nat) :
    load s L (n+1)=load s L n+rangeSize (run s n) L := by
  unfold load
  rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]

theorem end_swap (s : State) (x : Nat) (hd : d≤z) :
    rangeSize (run s d) (x+z+1) + rangeSize (run s z) (x+d) ≤
      rangeSize (run s d) (x+z) + rangeSize (run s z) (x+d+1) := by
  have ht := submodular (run s d) (z-d) (x+d) 1
  rwa [←run_add,Nat.add_sub_of_le hd,show z-d+(x+d)=x+z by omega] at ht

theorem sweep (s : State) (x : Nat) (hd : d≤z) :
    load s (x+z+1) d + rangeSize (run s z) x ≤
      load s (x+z) d + rangeSize (run s z) (x+d) := by
  induction d with
  | zero => rw [Nat.add_zero,load_zero,load_zero];exact Nat.le_refl _
  | succ d ih =>
    have ht := ih (by omega)
    have hh := end_swap s x (show d≤z by omega)
    rw [load_succ,load_succ,show x+(d+1)=x+d+1 by omega]
    omega

theorem interpolate (s : State) (x b a : Nat) :
    load s (x+(b+a)) b + load (run s b) x a ≤ load s (x+b) (b+a) := by
  induction a with
  | zero =>
    rw [Nat.add_zero,load_zero,Nat.add_zero]
    exact Nat.le_refl _
  | succ a ih =>
    have hs := sweep s x (show b≤b+a by omega)
    rw [show b+(a+1)=b+a+1 by omega,show x+(b+a+1)=x+(b+a)+1 by omega,
      load_succ _ x,load_succ _ (x+b),
      ←run_add]
    omega

theorem load_floor {r L : Nat} (h : ∀ t, r≤rangeSize t L) (s : State) (n : Nat) :
    r*n≤load s L n := by
  induction n with
  | zero => rw [Nat.mul_zero];exact Nat.zero_le _
  | succ n ih =>
    rw [Nat.mul_succ,load_succ]
    exact Nat.add_le_add ih (h _)

theorem chord {r R x b a : Nat}
    (h₀ : ∀ t, r≤rangeSize t x) (h₁ : ∀ t, R≤rangeSize t (x+(b+a))) (s : State) :
    R*b+r*a≤load s (x+b) (b+a) :=
  Nat.le_trans (Nat.add_le_add (load_floor h₁ _ _) (load_floor h₀ _ _))
    (interpolate s x b a)

end
end LangtonsAnt.RangePower.Root.TraceBook.Slide
