import ScalePatterns

/-!
# The weighted quadrant encoding is injective on times at fixed pose

Fix the head position, heading, quadrant, shape, and ordered coordinates.
The board on the resulting closed quadrant is specified exactly, so
the corner-return theorem allows at most one such instant.
-/
namespace LangtonsAnt.Hamming.Scales

private def toggled (c : Board) (xs : List Point) : Board :=
  fun p => if p ∈ xs then !(c p) else c p

/-- A projected key: the rest of the board is unconstrained. -/
def Key (c : Board) (p : Point) (d r : Direction) (xs : List Point) (u : State) : Prop :=
  u.pos = p ∧ u.dir = d ∧ Clear (toggled c xs) r u

theorem key_unique (c : Board) (p : Point) (d r : Direction) (xs : List Point)
    (s : State) (n : Nat) : count (Key c p d r xs) s n ≤ 1 := by
  apply count_unique
  rintro i j ⟨hi,hd,hc⟩ ⟨hj,he,hf⟩
  exact clear_unique s hc hf (hi.trans hj.symm) (hd.trans he.symm)

theorem key_of_marks {c : Board} {u : State} {zs : List Tag}
    (h : ∀ q, q ∈ zs.map Prod.fst ↔ u.board q ≠ c q) (r : Direction) :
    Key c u.pos u.dir r ((part r u.pos zs).map Prod.fst) u := by
  refine ⟨rfl,rfl,fun q hq => ?_⟩
  have hm : q ∈ (part r u.pos zs).map Prod.fst ↔ u.board q ≠ c q := by
    rw [← h]
    constructor
    · intro ht
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
      exact List.mem_map_of_mem (mem_part.mp hz).1
    · intro ht
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
      exact List.mem_map_of_mem (mem_part.mpr ⟨hz,hq⟩)
  simp only [toggled,hm]
  cases u.board q <;> cases c q <;> decide

def Projected (c : Board) (p : Point) (d r : Direction) (k W B : Nat) (u : State) : Prop :=
  ∃ a ∈ shapes k W, ∃ xs ∈ patterns p B a, Key c p d r xs u

theorem projected_count (c : Board) (p : Point) (d r : Direction) (k W : Nat) {B : Nat}
    (hB : 0 < B) (s : State) (n : Nat) :
    count (Projected c p d r k W B) s n ≤ 2^(2*k+W)*(3*B)^W := by
  unfold Projected
  refine Nat.le_trans (count_union _ _ (C := (3*B)^W) ?_)
    (Nat.mul_le_mul_right _ (shapes_length k W))
  intro a ha
  have h := count_union (patterns p B a) (Key c p d r) (s := s) (n := n)
    (fun xs _ => key_unique c p d r xs s n)
  rw [Nat.mul_one] at h
  exact Nat.le_trans h (Nat.le_trans (patterns_length p hB a)
    (Nat.pow_le_pow_right (by omega) (mem_shapes.mp ha).2))

theorem label_ball {c : Board} {k B : Nat} {u : State} (h : Labeled c k B u) : Ball c k u := by
  obtain ⟨zs,hl,_,_,hm⟩ := h
  exact ⟨zs.map Prod.fst,by rw [List.length_map];exact hl,fun p hp => (hm p).mpr hp⟩

theorem project {c : Board} {k B : Nat} {u : State} (h : Labeled c k B u) :
    ∃ r ∈ dirs, Projected c u.pos u.dir r k (quota k / 2) B u := by
  obtain ⟨zs,hl,hw,hn,hm⟩ := h
  obtain ⟨r,hr⟩ := cheap u.pos zs hw
  let ys := part r u.pos zs
  have hy : ys.length ≤ k := Nat.le_trans (List.length_filter_le _ _) hl
  exact ⟨r,mem_dirs _,ys.map (price u.pos),
    mem_shapes.mpr ⟨by rw [List.length_map];exact hy,hr⟩,
    ys.map Prod.fst,in_patterns (fun z hz => hn z (mem_part.mp hz).1),key_of_marks hm r⟩

def units (k : Nat) := (2*k+3)^2 * (4 * (4 * 2^(2*k+quota k / 2)))

theorem labeled_count (c : Board) (k : Nat) {B : Nat} (hB : 0 < B) (s : State) (n : Nat) :
    count (Labeled c k B) s n ≤ units k * (3*B)^(quota k / 2) := by
  by_cases he : ∃ i < n, Ball c k (run s i)
  · obtain ⟨i,_,xs,hl,hc⟩ := he
    let a : Anchor s c k := ⟨i,xs,hl,hc⟩
    let P := fun u => ∃ p ∈ a.poses, ∃ d ∈ dirs, ∃ r ∈ dirs,
      Projected c p d r k (quota k / 2) B u
    have hm : count (Labeled c k B) s n ≤ count P s n :=
      count_mono (fun _ _ h => ⟨_,a.on_grid (label_ball h),_,mem_dirs _,project h⟩)
    apply Nat.le_trans hm
    unfold P units
    rw [← a.poses_length,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc]
    apply count_union a.poses
    intro p _
    change _ ≤ dirs.length * (dirs.length * _)
    apply count_union dirs
    intro d _
    apply count_union dirs
    intro r _
    exact projected_count c p d r _ _ hB s n
  · rw [count_none (fun i hi h => he ⟨i,hi,label_ball h⟩)]
    exact Nat.zero_le _

end LangtonsAnt.Hamming.Scales
