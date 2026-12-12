import ReturnAveraging

/-!
# A single sparse ray forces uniform zero visit density at every site

Sparse means zero upper Banach density in time: the low-frequency
estimate is eventually valid for every sufficiently long interval,
uniformly in its starting time, at a fixed site. This is weaker than
permanent departure from that site.
-/
namespace LangtonsAnt.Returns
open DiagonalStrip

def Sparse (s : State) (p : Point) : Prop :=
  ∀ k : Nat, ∃ C : Nat, ∀ T n : Nat, k*visits (run s T) p n ≤ n+C

def Frequent (s : State) (p : Point) : Prop :=
  ∃ k : Nat, 0 < k ∧ ∀ N : Nat, ∃ T n : Nat, N ≤ n ∧ n < k*visits (run s T) p n

variable {s : State} {p : Point}

theorem sparse_iff : Sparse s p ↔
    ∀ k : Nat, ∃ N : Nat, ∀ T n : Nat, N ≤ n → k*visits (run s T) p n ≤ n := by
  constructor
  · intro h k
    obtain ⟨C,hC⟩ := h (2*k)
    refine ⟨C,fun T n hn => ?_⟩
    have := hC T n
    rw [Nat.mul_assoc] at this
    omega
  · intro h k
    obtain ⟨N,hN⟩ := h k
    refine ⟨k*N,fun T n => ?_⟩
    by_cases hn : N ≤ n
    · have := hN T n hn;omega
    · have := Nat.mul_le_mul_left k (Nat.le_trans (visits_le (run s T) p n)
        (Nat.le_of_not_ge hn))
      omega

theorem frequent_iff : Frequent s p ↔ ¬ Sparse s p := by
  rw [sparse_iff]
  constructor
  · rintro ⟨k,_,h⟩ hs
    obtain ⟨N,hN⟩ := hs k
    obtain ⟨T,n,hn,hv⟩ := h N
    exact Nat.not_le.mpr hv (hN T n hn)
  · intro h
    simp only [Classical.not_forall,not_exists,Nat.not_le] at h
    obtain ⟨k,hk⟩ := h
    refine ⟨k,?_,fun N => ?_⟩
    · obtain ⟨T,n,_,h'⟩ := hk 0
      by_cases h0 : k = 0
      · simp [h0] at h'
      · omega
    obtain ⟨T,n,hn,hv⟩ := hk N
    exact ⟨T,n,hn,hv⟩

theorem Quiet.sparse (h : Quiet s p) : Sparse s p := by
  obtain ⟨U,hU⟩ := h.eventual
  intro k
  refine ⟨k*U,fun T n => ?_⟩
  have hsub : visitTimes (run s T) p n ⊆ List.range U := by
    intro j hj
    obtain ⟨_,hp⟩ := mem_visitTimes.mp hj
    rw [← run_add] at hp
    exact List.mem_range.mpr (Nat.lt_of_not_le (fun h => hU (T+j) (by omega) hp))
  have hl := (visitTimes_nodup _ _ _).length_le_of_subset hsub
  rw [List.length_range] at hl
  exact Nat.le_trans (Nat.mul_le_mul_left k hl) (Nat.le_add_left _ _)

theorem Frequent.often (h : Frequent s p) : Often s p :=
  Classical.byContradiction (fun hq => frequent_iff.mp h (Quiet.sparse hq))

theorem visits_rotate (s : State) (r : Direction) (p : Point) (n : Nat) :
    visits (rotateState r s) (rotatePoint r p) n = visits s p n := by
  unfold visits visitTimes
  have he (i : Nat) :
      (run (rotateState r s) i).pos = rotatePoint r p ↔ (run s i).pos = p := by
    rw [rotate_run]
    change rotatePoint r (run s i).pos = rotatePoint r p ↔ _
    exact ⟨fun h => by simpa using congrArg (rotatePoint (inverseRotation r)) h,
      fun h => by rw [h]⟩
  simp only [he]

theorem Sparse.rotate (h : Sparse s p) (r : Direction) :
    Sparse (rotateState r s) (rotatePoint r p) := by
  intro k
  obtain ⟨C,hC⟩ := h k
  refine ⟨C,fun T n => ?_⟩
  rw [rotate_run,visits_rotate]
  exact hC T n

theorem sparse_rotate_iff (r : Direction) :
    Sparse (rotateState r s) (rotatePoint r p) ↔ Sparse s p :=
  ⟨fun h => by simpa using h.rotate (inverseRotation r),fun h => h.rotate r⟩

theorem Sparse.southwest
    (h : ∀ i : Nat, Sparse s (p.1+i,p.2+1)) : Sparse s p := by
  intro k
  let D := 32*(k*k)
  have uniform (m : Nat) : ∃ C : Nat, ∀ i : Nat, i < m → ∀ T n : Nat,
      D*(visits (run s T) (p.1+i,p.2+1) n + 4) ≤ n+C := by
    induction m with
    | zero => exact ⟨0,by simp⟩
    | succ m ih =>
      obtain ⟨C,hC⟩ := ih
      obtain ⟨E,hE⟩ := h m D
      refine ⟨C+E+D*4,fun i hi T n => ?_⟩
      by_cases he : i = m
      · subst i
        rw [Nat.mul_add]
        have := hE T n
        omega
      · have := hC i (by omega) T n
        omega
  obtain ⟨C,hC⟩ := uniform (4*k)
  exact ⟨C,fun T n => averaged_current _ _ _ _ _ (fun i hi => hC i hi T n)⟩

theorem sparse_quadrant {X Y : Int} (h : ∀ x ≥ X, Sparse s (x,Y)) :
    ∀ x ≥ X, ∀ y ≤ Y, Sparse s (x,y) := by
  have row (d : Nat) : ∀ x ≥ X, Sparse s (x,Y-d) := by
    induction d with
    | zero => simpa using h
    | succ d ih =>
      intro x hx
      apply Sparse.southwest
      intro i
      change Sparse s (x+i,Y-↑(d+1)+1)
      rw [show Y-↑(d+1)+1=Y-d by omega]
      exact ih _ (by omega)
  intro x hx y hy
  have := row (Y-y).toNat x hx
  rwa [show Y-↑(Y-y).toNat=y by omega] at this

theorem sparse_ray {X Y : Int} (h : ∀ x ≥ X, Sparse s (x,Y)) : ∀ p, Sparse s p := by
  have right := sparse_quadrant h
  have down : ∀ z ≥ -Y, Sparse (rotateState .west s) (z,X) := by
    intro z hz
    have ht := (right X (Int.le_refl _) (-z) (by omega)).rotate .west
    simpa [rotatePoint] using ht
  have row (x : Int) : Sparse s (x,Y) := by
    by_cases hx : X ≤ x
    · exact h x hx
    · apply (sparse_rotate_iff .west).mp
      exact sparse_quadrant down (-Y) (Int.le_refl _) x (by omega)
  intro q
  by_cases hy : q.2 ≤ Y
  · exact sparse_quadrant (X := q.1) (fun x _ => row x) q.1 (Int.le_refl _) _ hy
  · apply (sparse_rotate_iff .south).mp
    apply sparse_quadrant (X := -q.1) (Y := -Y)
    · intro x _
      simpa [rotatePoint] using (row (-x)).rotate .south
    · exact Int.le_refl _
    · omega

theorem sparse_oriented_ray (r : Direction) {X Y : Int}
    (h : ∀ x ≥ X, Sparse (rotateState r s) (x,Y)) : ∀ p, Sparse s p :=
  fun p => (sparse_rotate_iff r).mp (sparse_ray h (rotatePoint r p))

/-- Just one ray of sites individually left behind suffices; the times
of permanent departure need not be bounded along that ray. -/
theorem sparse_of_quiet_ray (r : Direction) {X Y : Int}
    (h : ∀ x ≥ X, Quiet (rotateState r s) (x,Y)) : ∀ p, Sparse s p :=
  sparse_oriented_ray r (fun x hx => (h x hx).sparse)

theorem Frequent.every_ray (h : Frequent s p) (r : Direction) (X Y : Int) :
    ∃ x ≥ X, Frequent (rotateState r s) (x,Y) := by
  apply Classical.byContradiction
  intro hn
  apply frequent_iff.mp h
  apply sparse_oriented_ray r (X := X) (Y := Y)
  intro x hx
  exact Classical.byContradiction (fun hh => hn ⟨x,hx,frequent_iff.mpr hh⟩)

end LangtonsAnt.Returns
