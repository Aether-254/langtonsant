import QuietPascalChoose

/-!
# Feasibility of a scalar endpoint pair

d is the number of decreases. A valid walk from x to y in m
slots has x+m=y+2d with d≤m. Conversely put all increases first
to see that the constraint is sufficient, even at the floor zero.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HuePascal
open HueBallot (ways)

variable {x y m d : Nat}

theorem descents (h : 0<ways x y m) : ∃ d≤m, x+m=y+2*d := by
  induction m generalizing x with
  | zero =>
    rw [ways] at h
    split at h <;> first | omega | exact ⟨0,by omega,by omega⟩
  | succ m ih =>
    rw [ways] at h
    by_cases hu : 0<ways (x+1) y m
    · obtain ⟨d,hd,he⟩ := ih hu
      exact ⟨d,by omega,by omega⟩
    by_cases hx : x=0
    · rw [ite_eq_left hx] at h
      omega
    rw [ite_eq_right hx] at h
    obtain ⟨d,hd,he⟩ := ih (show 0<ways (x-1) y m by omega)
    exact ⟨d+1,by omega,by omega⟩

theorem feasible (hd : d≤m) (he : x+m=y+2*d) : 0<ways x y m := by
  induction m generalizing x d with
  | zero =>
    rw [ways,ite_eq_left (by omega : x=y)]
    decide
  | succ m ih =>
    rw [ways]
    by_cases hh : d≤m
    · have := ih (x:=x+1) hh (by omega)
      omega
    have hp : x≠0 := by omega
    have := ih (x:=x-1) (d:=d-1) (by omega) (by omega)
    rw [ite_eq_right hp]
    omega

theorem admissible :
    0<ways x y m ↔ y≤x+m ∧ x≤y+m ∧ (x+m-y)%2=0 := by
  constructor
  · intro h
    obtain ⟨d,hd,he⟩ := descents h
    omega
  intro h
  exact feasible (d:=(x+m-y)/2) (by omega) (by omega)

theorem uphill (he : x+m=y) : ways x y m=1 := by
  induction m generalizing x with
  | zero =>
    rw [ways,ite_eq_left (by omega : x=y)]
  | succ m ih =>
    have hs : ways (x-1) y m=0 := by
      by_cases hp : 0<ways (x-1) y m
      · have := admissible.mp hp
        omega
      omega
    simp [ways,hs,ih (x:=x+1) (by omega)]

end LangtonsAnt.BlackCountBound.Sluice.HuePascal
