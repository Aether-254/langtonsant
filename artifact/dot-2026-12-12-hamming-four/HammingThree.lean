import HammingGrid

/-!
# A uniform finite visit bound at Hamming radii two and three

A hit with a discrepancy on the anchor grid is in a smaller ball obtained
by toggling that reference bit. For all other hits, one closed quadrant
agrees completely with the reference. With pose and quadrant fixed this
can happen at most once. Neither the orbit nor the reference needs to
have finite support.
-/
namespace LangtonsAnt.Hamming
open BoardTrace

theorem count_cases {P Q R : State → Prop} {s : State} {n : Nat}
    (h : ∀ i < n, P (run s i) → Q (run s i) ∨ R (run s i)) :
    count P s n ≤ count Q s n + count R s n := by
  have hs : slots P s n ⊆ slots Q s n ++ slots R s n := by
    intro j hj
    obtain ⟨hj,hp⟩ := mem_slots.mp hj
    apply List.mem_append.mpr
    exact (h j hj hp).imp (fun hq => mem_slots.mpr ⟨hj,hq⟩) (fun hr => mem_slots.mpr ⟨hj,hr⟩)
  have hd : (slots P s n).Nodup := List.nodup_range.filter _
  simpa only [count,List.length_append] using hd.length_le_of_subset hs

theorem count_none {P : State → Prop} {s : State} {n : Nat} (h : ∀ i < n, ¬ P (run s i)) :
    count P s n = 0 := by
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  exact fun j hj => h j (mem_slots.mp hj).1 (mem_slots.mp hj).2

theorem count_unique {P : State → Prop} {s : State} {n : Nat}
    (h : ∀ i j, P (run s i) → P (run s j) → i = j) : count P s n ≤ 1 := by
  by_cases he : ∃ i < n, P (run s i)
  · obtain ⟨i,_,hp⟩ := he
    have hs : slots P s n ⊆ [i] := fun j hj => List.mem_singleton.mpr
      (h j i (mem_slots.mp hj).2 hp)
    have hd : (slots P s n).Nodup := List.nodup_range.filter _
    exact hd.length_le_of_subset hs
  · rw [count_none (fun i hi hp => he ⟨i,hi,hp⟩)]
    decide

theorem count_union {α : Type} (xs : List α) (f : α → State → Prop)
    {s : State} {n C : Nat} (hf : ∀ x ∈ xs, count (f x) s n ≤ C) :
    count (fun u => ∃ x ∈ xs, f x u) s n ≤ xs.length*C := by
  induction xs with
  | nil =>
    rw [count_none (by simp)]
    exact Nat.zero_le _
  | cons x xs ih =>
    have hb := hf x (by simp)
    have ht := ih (fun a h => hf a (by simp [h]))
    apply Nat.le_trans (count_cases (Q := f x) (R := fun u => ∃ a ∈ xs, f a u) ?_)
    · rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ht hb
    · rintro _ _ ⟨a,ha,h⟩
      rcases List.mem_cons.mp ha with rfl | hm
      · exact Or.inl h
      · exact Or.inr ⟨a,hm,h⟩

def dirs : List Direction := [.north,.east,.south,.west]

theorem mem_dirs (r : Direction) : r ∈ dirs := by cases r <;> simp [dirs]

def vacant (c : Board) (ps : List Point) (s : State) : Prop :=
  ∃ p ∈ ps, ∃ d ∈ dirs, ∃ r ∈ dirs, s.pos = p ∧ s.dir = d ∧ Clear c r s

theorem vacant_count (c : Board) (ps : List Point) (s : State) (n : Nat) :
    count (vacant c ps) s n ≤ ps.length*16 := by
  unfold vacant
  apply count_union ps
  intro p _
  change _ ≤ dirs.length*(dirs.length*1)
  apply count_union dirs
  intro d _
  apply count_union dirs
  intro r _
  apply count_unique
  rintro i j ⟨hi,hd,hc⟩ ⟨hj,he,hf⟩
  exact clear_unique s hc hf (hi.trans hj.symm) (hd.trans he.symm)

theorem occupancy_step {k C : Nat} (hk : k+1 ≤ 3)
    (h : ∀ (c : Board) (s : State) (n : Nat), count (Ball c k) s n ≤ C)
    (c : Board) (s : State) (n : Nat) :
    count (Ball c (k+1)) s n ≤ (3*(k+1)+3)^2*C + (2*(k+1)+3)^2*16 := by
  by_cases he : ∃ i < n, Ball c (k+1) (run s i)
  · obtain ⟨i,_,xs,hl,hc⟩ := he
    let a : Anchor s c (k+1) := ⟨i,xs,hl,hc⟩
    let f := fun q => Ball (flip c q) k
    have hf := count_union a.cells f (s := s) (n := n) (fun q _ => h _ _ _)
    have hv := vacant_count c a.poses s n
    rw [a.poses_length] at hv
    apply Nat.le_trans (count_cases (Q := fun u => ∃ q ∈ a.cells, f q u)
      (R := vacant c a.poses) ?_)
    · exact Nat.add_le_add (Nat.le_trans hf (Nat.mul_le_mul_right C a.cells_length)) hv
    · intro j _ hj
      obtain ⟨r,hr⟩ := a.good_quadrant hk hj
      by_cases hm : ∃ q ∈ a.cells, (run s j).board q ≠ c q
      · obtain ⟨q,hq,hd⟩ := hm
        exact Or.inl ⟨q,hq,shrink hj hd⟩
      · exact Or.inr ⟨_,a.on_grid hj,_,mem_dirs _,r,mem_dirs r,rfl,rfl,
          fun q hq => Classical.byContradiction fun hd => hm ⟨q,hr q hd hq,hd⟩⟩
  · rw [count_none (fun i hi hp => he ⟨i,hi,hp⟩)]
    exact Nat.zero_le _

theorem two_bound (c : Board) (s : State) (n : Nat) :
    count (Ball c 2) s n ≤ 1027 :=
  occupancy_step (k := 1) (by decide) one_three c s n

theorem three_bound (c : Board) (s : State) (n : Nat) :
    count (Ball c 3) s n ≤ 149184 :=
  occupancy_step (k := 2) (by decide) two_bound c s n

theorem eventual_avoid {P : State → Prop} {s : State} {C : Nat}
    (h : ∀ n, count P s n ≤ C) : ∃ T, ∀ n ≥ T, ¬ P (run s n) := by
  apply Classical.byContradiction
  intro he
  simp only [not_exists,Classical.not_forall,Classical.not_not] at he
  have hg (K : Nat) : ∃ n, K ≤ count P s n := by
    induction K with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ K ih =>
      obtain ⟨m,hm⟩ := ih
      obtain ⟨i,hi,hp⟩ := he m
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
      exact ⟨m+j+1,by rw [count_step,ite_eq_left hp,count_add];omega⟩
  obtain ⟨n,hn⟩ := hg (C+1)
  have := h n
  omega

theorem three_finite (c : Board) (s : State) : ∃ T, ∀ n ≥ T, ¬ Ball c 3 (run s n) :=
  eventual_avoid (three_bound c s)

/-- Unconditional: no singleton certificate (or blank highway) is needed. -/
theorem eventual_four (s : State) :
    ∃ T, ∀ n ≥ T, ∀ xs : List Point, (∀ p, (run s n).board p = true → p ∈ xs) →
      4 ≤ xs.length := by
  obtain ⟨T,hT⟩ := three_finite (fun _ => false) s
  refine ⟨T,fun n hn xs hx => ?_⟩
  exact Nat.lt_of_not_le fun hl => hT n hn ((white_ball 3 _).mpr ⟨xs,hl,hx⟩)

end LangtonsAnt.Hamming
