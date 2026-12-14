import NearOblique

/-!
# Escape from a narrow strip in any signed direction

The run need not be known a priori to move south. An infinite run
confined in a nonvertical strip is unbounded vertically, since a
finite vertical range would then also bound the horizontal range.
-/

namespace LangtonsAnt.NearAxis

def spread (a b : Int) : Int := max (bound a.natAbs b) (bound b.natAbs a)

variable {a b L U : Int} {s : State}

private theorem lower_if_not_south (h : ¬ South s) :
    ∃ Y : Int, ∀ t, Y<(run s t).pos.2 := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro Y
  apply Classical.byContradiction
  intro he
  exact hn ⟨Y,fun t => Int.lt_of_not_ge (fun ht => he ⟨t,ht⟩)⟩

theorem unbounded (ha : 0<a) (hstrip : InStrip a b L U s) :
    South s ∨ South (rotateState .south s) := by
  by_cases hs : South s
  · exact Or.inl hs
  right
  apply Classical.byContradiction
  intro hn
  obtain ⟨Y,hY⟩ := lower_if_not_south hs
  obtain ⟨Z,hZ⟩ := lower_if_not_south hn
  let A := min 0 (L-max (b*Y) (b*(-Z)))
  let C := max 0 (U-min (b*Y) (b*(-Z)))
  let cells := (List.range (C-A+1).toNat).flatMap fun i : Nat =>
    (List.range (-Z-Y+1).toNat).map fun j : Nat => (A+i,Y+j)
  obtain ⟨t,ht⟩ := escapes_finite_set s cells
  have htop := hZ t
  rw [rotate_run] at htop
  change Z < -(run s t).pos.2 at htop
  have hbot := hY t
  have hband := hstrip t
  have hy : min (b*Y) (b*(-Z)) ≤ b*(run s t).pos.2 ∧
      b*(run s t).pos.2 ≤ max (b*Y) (b*(-Z)) := by
    by_cases hb : 0≤b
    · have := Int.mul_le_mul_of_nonneg_left (show Y≤(run s t).pos.2 by omega) hb
      have := Int.mul_le_mul_of_nonneg_left (show (run s t).pos.2≤ -Z by omega) hb
      omega
    · have := Int.mul_le_mul_of_nonneg_left (show Y≤(run s t).pos.2 by omega)
        (show 0≤ -b by omega)
      have h := Int.mul_le_mul_of_nonneg_left (show (run s t).pos.2≤ -Z by omega)
        (show 0≤ -b by omega)
      rw [Int.neg_mul,Int.neg_mul] at this h
      omega
  have hx : A≤(run s t).pos.1 ∧ (run s t).pos.1≤C := by
    unfold A C
    by_cases hp : 0≤(run s t).pos.1
    · have := Int.mul_le_mul_of_nonneg_right (show 1≤a by omega) hp
      rw [Int.one_mul] at this
      omega
    · have := Int.mul_le_mul_of_nonneg_right (show 1≤a by omega)
        (show 0≤ -(run s t).pos.1 by omega)
      rw [Int.one_mul,Int.mul_neg] at this
      omega
  apply ht
  apply List.mem_flatMap.mpr
  refine ⟨((run s t).pos.1-A).toNat,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨((run s t).pos.2-Y).toNat,List.mem_range.mpr (by omega),
    by apply Prod.ext <;> dsimp only <;> omega⟩

theorem one_side (ha : 0<a) (hf : FiniteSupport s.board) (hstrip : InStrip a b L U s) :
    bound a b≤U-L := by
  rcases unbounded ha hstrip with h|h
  · exact south_width ha hf h hstrip
  · rw [show U-L= -L-(-U) by omega]
    apply south_width ha (finiteSupport_rotate hf .south) h
    intro t
    have := hstrip t
    rw [rotate_run]
    simp only [rotateState,rotatePoint,Int.mul_neg]
    omega

theorem unsigned (hf : FiniteSupport s.board) (hstrip : InStrip a b L U s) :
    bound a.natAbs b ≤ U-L := by
  by_cases ha : 0<a
  · rw [←Int.eq_natAbs_of_nonneg (by omega : 0≤a)]
    exact one_side ha hf hstrip
  by_cases hz : a=0
  · have := hstrip 0
    subst a
    simp only [bound,cost,gap,Int.natAbs_zero,Int.natCast_zero,Int.mul_zero]
    omega
  have he : (a.natAbs:Int) = -a := by omega
  have hb : bound (-a) b=bound (-a) (-b) := by simp [bound]
  rw [he,hb,show U-L= -L-(-U) by omega]
  apply one_side (by omega) hf
  intro t
  have := hstrip t
  simp only [Int.neg_mul]
  omega

theorem strip_width (hf : FiniteSupport s.board) (hstrip : InStrip a b L U s) :
    spread a b ≤ U-L := by
  have hx := unsigned hf hstrip
  have hy := unsigned (a:=b) (b:=-a) (L:=L) (U:=U) (finiteSupport_rotate hf .east) (by
    intro t
    have := hstrip t
    rw [rotate_run]
    simp only [rotateState,rotatePoint,Int.neg_mul,Int.mul_neg,Int.neg_neg]
    omega)
  rw [show bound b.natAbs (-a)=bound b.natAbs a by simp [bound]] at hy
  unfold spread
  omega

/-- Every fixed strip narrower than the bound is violated at arbitrarily
late times. This is not a permanent exit or a positive-speed statement. -/
theorem escape (hf : FiniteSupport s.board) (h : U-L<spread a b) (T : Nat) :
    ∃ n, T≤n ∧ (a*(run s n).pos.1+b*(run s n).pos.2<L ∨
      U<a*(run s n).pos.1+b*(run s n).pos.2) := by
  apply Classical.byContradiction
  intro hn
  apply Int.not_le_of_gt h
  apply strip_width (finiteSupport_run s hf T)
  intro i
  rw [←run_add]
  have hv : ¬ (a*(run s (T+i)).pos.1+b*(run s (T+i)).pos.2<L ∨
      U<a*(run s (T+i)).pos.1+b*(run s (T+i)).pos.2) :=
    fun he => hn ⟨T+i,by omega,he⟩
  omega

end LangtonsAnt.NearAxis
