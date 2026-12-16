import QuietRankShift

/-!
# Optimal majorant for these constraints, not sharpness for ant runs

Among vectors indexed by the ranks 1,…,m which dominate the
decreasing order statistics of the radii and have successive
drops at least two, height is the pointwise least. Consequently
the bill dominates the sum of radii as well as the square law.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankArea

structure Majorant (s : State) (n : Nat) (xs : List Point) (u : Nat → Nat) : Prop where
  covers : ∀ j D, 0<j → j≤size s n xs D → D≤u j
  falls : ∀ j, 0<j → j<xs.length → u (j+1)+2≤u j

def moment (s : State) (n : Nat) (xs : List Point) := (xs.map (radius s n)).sum

variable {s : State} {xs : List Point} {u : Nat → Nat} {n j k : Nat}

theorem admissible (hd : xs.Nodup) (s : State) (n : Nat) :
    Majorant s n xs (height s n xs) := by
  refine ⟨?_,fun _ hj hm => slope hd hj hm s n⟩
  intro j D hj hr
  have := threshold hd hj hr
  omega

theorem spaced (h : Majorant s n xs u) (hj : 0<j) (hk : j≤k) (hm : k≤xs.length) :
    u k+2*(k-j)≤u j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : j=k+1
    · simp [he]
    have := ih (by omega) (by omega)
    have := h.falls k (by omega) (by omega)
    omega

theorem minimum (hd : xs.Nodup) (h : Majorant s n xs u) (hj : 0<j) :
    height s n xs j≤u j := by
  apply (exact_height hd hj).mpr
  intro D hr
  have := spaced h hj hr (List.length_filter_le _ _)
  have := h.covers (size s n xs D) D (by omega) (Nat.le_refl _)
  omega

theorem optimum (hd : xs.Nodup) (s : State) (n : Nat) (u : Nat → Nat) :
    (∀ j, 0<j → height s n xs j≤u j) ↔
      ∃ v, Majorant s n xs v ∧ ∀ j, 0<j → v j≤u j := by
  constructor
  · exact fun h => ⟨_,admissible hd s n,h⟩
  rintro ⟨v,hv,hh⟩ j hj
  exact Nat.le_trans (minimum hd hv hj) (hh j hj)

theorem sum_perm {as bs : List Nat} (h : as.Perm bs) : as.sum=bs.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem moment_le (hd : xs.Nodup) (s : State) (n : Nat) : moment s n xs≤price s n xs := by
  suffices ∀ m, xs.length=m → moment s n xs≤price s n xs from this _ rfl
  intro m
  induction m generalizing xs with
  | zero =>
    intro hm
    have := List.length_eq_zero_iff.mp hm
    simp [this,moment]
  | succ m ih =>
    intro hm
    obtain ⟨p,hp⟩ := farthest s n (xs:=xs) (List.length_pos_iff.mp (by omega))
    have hh := ih (xs:=xs.erase p) (hd.erase p)
      ((List.length_erase_of_mem hp.1).trans (by omega))
    rw [step hd hp,moment,sum_perm ((List.perm_cons_erase hp.1).map (radius s n)),
      List.map_cons,List.sum_cons]
    exact Nat.add_le_add (first hd hp.1 _ _) hh

end LangtonsAnt.BlackCountBound.Sluice.RankArea
