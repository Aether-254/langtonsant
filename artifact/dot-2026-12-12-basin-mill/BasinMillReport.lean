import BasinMillFourth

/-!
# Uniform prices for maximal occupied runs

No periodicity. This is the number of distinct query times
in the rank-r fence. Only m=3 can attain nine times per low;
the bound makes no assertion of attainment.
-/
namespace LangtonsAnt.Basin.Mill
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove
open Weir Levee Sluice Headgate

variable {s : State} {q : Bool} {r x y z w : Int} {m n d u i j k t : Nat}


def rate (m : Nat) :=
  if m=1 then 10 else if m=2 then 19 else
    2*(m+Dike.peaks m) + (if m%3=2 then 4 else 3)

theorem price (a : Line s q x r m) (h : 1≤m) :
    Credit (rate m) (Fence s q x (x+m) r) := by
  by_cases e : m=1
  · subst m;exact Cove.single a
  by_cases f : m=2
  · subst m;exact Sluice.halo a (by decide) (Cistern.six a)
  have p := Dike.high (runOf a) h
  simp only [rate,ite_eq_right e,ite_eq_right f]
  by_cases hm : m%3=2
  · rw [ite_eq_left hm]
    by_cases u : Row s q (x+1) (r+2) m (Dike.peaks m+1)
    · exact Cove.cut (Sluice.halo a (by omega) u) (by omega)
    have eq : m=5+3*((m-5)/3) := by omega
    have extra : Credit 4 (Bonus s q x r m) := by
      cases q
      · exact eastEnd a eq u
      exact westEnd (w:=x+↑(3*((m-5)/3))) a eq rfl u
    exact Cove.cut (Headgate.bounty a p extra) (by omega)
  rw [ite_eq_right hm]
  exact Sluice.halo a (by omega) p

theorem estimate (h : 1≤m) :
    11*m≤3*Dike.peaks m+(if m%3=2 then 7 else 6) := by
  unfold Dike.peaks
  have e : m%3=0 ∨ m%3=1 ∨ m%3=2 := by omega
  rcases e with e|e|e
  · have b : 11*(m/3)-2 ≤ (11*m-5)/3 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    split <;> omega
  · have b : 11*(m/3)+2 ≤ (11*m-5)/3 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    split <;> omega
  rw [ite_eq_left e]
  omega

theorem nine (h : 1≤m) : 9*m+(if m=3 then 0 else 1)≤rate m := by
  have v := estimate h
  unfold rate
  split at v <;> repeat' first | omega | split

theorem charge (h : 1≤m) : 28*m≤3*rate m+3 := by
  have v := estimate h
  unfold rate
  split at v <;> repeat' first | omega | split

end LangtonsAnt.Basin.Mill
