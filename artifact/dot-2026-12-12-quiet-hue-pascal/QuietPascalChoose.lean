import QuietHueBallot

/-!
# Pascal coefficients with no external library

These are ordinary zero-extended binomial coefficients, including
the entries past the right edge of a row. Symmetry and monotonicity
up to the center give a uniform bound independent of endpoint data.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HuePascal

def choose : Nat → Nat → Nat
  | 0,k => if k=0 then 1 else 0
  | _+1,0 => 1
  | n+1,k+1 => choose n k+choose n (k+1)

def center (n : Nat) := choose n (n/2)

theorem left (n : Nat) : choose n 0=1 := by
  cases n <;> rfl

theorem beyond {n k : Nat} (h : n<k) : choose n k=0 := by
  induction n generalizing k with
  | zero => simp [choose,show k≠0 by omega]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose,ih (by omega),ih (by omega)]

theorem right (n : Nat) : choose n n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose,ih,beyond (by omega)]

theorem mirror {n i j : Nat} (h : i+j=n) : choose n i=choose n j := by
  induction n generalizing i j with
  | zero => rw [show i=j by omega]
  | succ n ih =>
    cases i with
    | zero => rw [left,show j=n+1 by omega,right]
    | succ i =>
      cases j with
      | zero => rw [left,show i+1=n+1 by omega,right]
      | succ j =>
        rw [choose,choose,ih (i:=i) (j:=j+1) (by omega),
          ih (i:=i+1) (j:=j) (by omega),Nat.add_comm]

theorem rising {n k : Nat} (h : 2*k+1≤n) : choose n k≤choose n (k+1) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases he : 2*k+1=n+1
    · exact Nat.le_of_eq (mirror (by omega))
    cases k with
    | zero => rw [left,choose,left];omega
    | succ k =>
      rw [choose,choose]
      exact Nat.add_le_add (ih (by omega)) (ih (by omega))

theorem ascending {n i j : Nat} (hl : i≤j) (hr : 2*j≤n) : choose n i≤choose n j := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    by_cases he : i=j+1
    · simp [he]
    exact Nat.le_trans (ih (by omega) (by omega)) (rising (by omega))

theorem maximum (n k : Nat) : choose n k≤center n := by
  unfold center
  by_cases hh : n<k
  · rw [beyond hh]
    omega
  by_cases hl : k≤n/2
  · exact ascending hl (by omega)
  rw [mirror (j:=n-k) (by omega)]
  exact ascending (by omega) (by omega)

end LangtonsAnt.BlackCountBound.Sluice.HuePascal
