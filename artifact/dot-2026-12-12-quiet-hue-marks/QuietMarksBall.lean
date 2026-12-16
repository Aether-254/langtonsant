import QuietMarksRoster

/-!
# Explicit truncated binomial prices

The unrestricted sign-schedule solver used Pascal coefficients.
Here the same coefficients price a different object: the set of
endpoint masks with at most k marks.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueMarks
open Pigment
open HuePascal (choose)
open Pigment.Gloss (volume)

def ball (n k : Nat) := ((List.range (k+1)).map (choose n)).sum

theorem origin (n : Nat) : ball n 0=1 := by
  simp [ball,HuePascal.left]

theorem next (n k : Nat) : ball n (k+1)=ball n k+choose n (k+1) := by
  rw [ball,List.range_succ,List.map_append,List.sum_append]
  simp [ball]

theorem empty (k : Nat) : ball 0 k=1 := by
  induction k with
  | zero => exact origin _
  | succ k ih => rw [next,ih,HuePascal.beyond (by omega)]

theorem split (n k : Nat) : ball (n+1) (k+1)=ball n (k+1)+ball n k := by
  induction k with
  | zero =>
    rw [next,next,origin,origin,choose]
    rw [HuePascal.left]
    omega
  | succ k ih =>
    rw [next,ih,next n (k+1),choose]
    have := next n k
    omega

theorem expansion (n k : Nat) : volume n k=ball n k := by
  induction n generalizing k with
  | zero => rw [volume,empty]
  | succ n ih =>
    cases k with
    | zero => rw [volume,origin]
    | succ k => rw [volume,split,ih,ih]

theorem binomial (n k : Nat) :
    10^n*size n k≤14*17^n*((List.range (k+1)).map (choose n)).sum := by
  have h := geometric n k
  rw [expansion] at h
  exact h

end LangtonsAnt.BlackCountBound.Sluice.HueMarks
