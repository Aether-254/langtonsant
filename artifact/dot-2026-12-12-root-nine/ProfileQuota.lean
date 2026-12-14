import RootProfile

/-!
# Exact threshold ladder above 11/100

Read this table as a bound on the number of hits on a path sustaining
the threshold at every prefix, not a bound on an arbitrary trajectory.
Each condition is a cross product with the threshold c/L.
-/

namespace LangtonsAnt.RangePower.Root.Profile

def quota (c L : Nat) : Nat :=
  if 9*c ≤ L then 15 else
  if 26*c ≤ 3*L then 13 else
  if 76*c ≤ 9*L then 12 else
  if 8*c ≤ L then 10 else
  if 15*c ≤ 2*L then 9 else
  if 48*c ≤ 7*L then 8 else
  if 32*c ≤ 5*L then 7 else
  if 5*c ≤ L then 5 else
  if 4*c ≤ L then 4 else 1

def horizon (c L : Nat) : Nat := L*quota c L/c

theorem quota_ok (c L : Nat) : quota c L ≤ 15 ∧ c*grade (quota c L) ≤ L*630 := by
  unfold quota
  repeat' split
  all_goals simp [grade] <;> omega

variable {c L j : Nat}

theorem quota_max (hj : j ≤ 15) (h : c*grade j ≤ L*630) : j ≤ quota c L := by
  unfold quota
  split
  · exact hj
  rename_i hn15
  have hj13 : j ≤ 13 := by
    apply Nat.le_of_not_gt
    intro hlo
    have he : j=14 ∨ j=15 := by omega
    rcases he with rfl|rfl <;>
      change c*5670 ≤ L*630 at h <;> omega
  split
  · exact hj13
  rename_i hn13
  have hj12 : j ≤ 12 := by
    apply Nat.le_of_not_gt
    intro hlo
    have he : j=13 := by omega
    rcases he with rfl <;>
      change c*5460 ≤ L*630 at h <;> omega
  split
  · exact hj12
  rename_i hn12
  have hj10 : j ≤ 10 := by
    apply Nat.le_of_not_gt
    intro hlo
    have he : j=11 ∨ j=12 := by omega
    rcases he with rfl|rfl <;>
      change c*5320 ≤ L*630 at h <;> omega
  split
  · exact hj10
  rename_i hn10
  have hj9 : j ≤ 9 := by
    apply Nat.le_of_not_gt
    intro hlo
    have he : j=10 := by omega
    rcases he with rfl <;>
      change c*5040 ≤ L*630 at h <;> omega
  split
  · exact hj9
  rename_i hn9
  have hj8 : j ≤ 8 := by
    apply Nat.le_of_not_gt
    intro hlo
    have he : j=9 := by omega
    rcases he with rfl <;>
      change c*4725 ≤ L*630 at h <;> omega
  split
  · exact hj8
  rename_i hn8
  have hj7 : j ≤ 7 := by
    apply Nat.le_of_not_gt
    intro hlo
    have he : j=8 := by omega
    rcases he with rfl <;>
      change c*4320 ≤ L*630 at h <;> omega
  split
  · exact hj7
  rename_i hn7
  have hj5 : j ≤ 5 := by
    apply Nat.le_of_not_gt
    intro hlo
    have he : j=6 ∨ j=7 := by omega
    rcases he with rfl|rfl <;>
      change c*4032 ≤ L*630 at h <;> omega
  split
  · exact hj5
  rename_i hn5
  have hj4 : j ≤ 4 := by
    apply Nat.le_of_not_gt
    intro hlo
    have he : j=5 := by omega
    rcases he with rfl <;>
      change c*3150 ≤ L*630 at h <;> omega
  split
  · exact hj4
  rename_i hn4
  have hj1 : j ≤ 1 := by
    apply Nat.le_of_not_gt
    intro hlo
    have he : j=2 ∨ j=3 ∨ j=4 := by omega
    rcases he with rfl|rfl|rfl <;>
      change c*2520 ≤ L*630 at h <;> omega
  exact hj1

end LangtonsAnt.RangePower.Root.Profile
