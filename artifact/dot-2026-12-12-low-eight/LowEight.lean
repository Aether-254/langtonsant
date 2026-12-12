import VirginKeys

/-!
# Eight black marks eventually survive outside every fixed finite set

The conclusion holds at every sufficiently late time. Neither time
averaging nor eventual standardness is assumed. The cutoff can depend
on the seed and on the finite set.
-/
namespace LangtonsAnt.LowBlack
open VirginCorner Hamming BoardTrace

def SevenBeyond (xs : List Point) (u : State) : Prop :=
  ∃ ys : List Point, ys.length ≤ 7 ∧ ∀ p, p ∉ xs → u.board p = true → p ∈ ys

theorem SevenBeyond.small {xs : List Point} {u : State} (h : SevenBeyond xs u) :
    Few u (xs.length+7) := by
  obtain ⟨ys,hl,hy⟩ := h
  refine ⟨xs++ys,by rw [List.length_append];omega,fun p hp => ?_⟩
  by_cases he : p ∈ xs
  · exact List.mem_append.mpr (Or.inl he)
  · exact List.mem_append.mpr (Or.inr (hy p he hp))

theorem SevenBeyond.not_opposed {xs : List Point} {u : State} {R : Nat}
    (h : SevenBeyond xs u) (hr : ∀ p ∈ xs, Small R p) : ¬ Opposed u R := by
  intro ho
  obtain ⟨zs,hd,hz,hm⟩ := ho.eight
  obtain ⟨ys,hl,hy⟩ := h
  have hs : zs ⊆ ys := fun p hp => hy p (fun he => (hm _ hp).1 (hr _ he)) (hm _ hp).2
  have := hd.length_le_of_subset hs
  omega

theorem seven_bound (s : State) (xs : List Point) :
    ∃ C, ∀ n, count (SevenBeyond xs) s n ≤ C := by
  by_cases hf : FiniteSupport s.board
  · obtain ⟨D,hD⟩ := bounded_heads hf (xs.length+7)
    obtain ⟨zs,hz⟩ := hf
    obtain ⟨R,hR⟩ := radius_list (s.pos :: (zs ++ xs ++ square D))
    have hs : Small R s.pos := hR _ (by simp)
    have hb (p : Point) (hp : s.board p = true) : Small R p := hR _ (by simp [hz p hp])
    have hx (p : Point) (hp : p ∈ xs) : Small R p := hR _ (by simp [hp])
    refine ⟨_,fun n => Nat.le_trans ?_ (miss_count hs hb n)⟩
    apply (show (slots (SevenBeyond xs) s n).Nodup from List.nodup_range.filter _).length_le_of_subset
    intro i hi
    obtain ⟨hi,h⟩ := mem_slots.mp hi
    exact mem_slots.mpr ⟨hi,hR _ (by simp [hD i h.small]),h.not_opposed hx⟩
  · refine ⟨0,fun n => Nat.le_of_eq (count_none ?_)⟩
    intro i _ h
    obtain ⟨ys,_,hy⟩ := h.small
    obtain ⟨zs,_,hz⟩ := run_cover s i
    apply hf
    refine ⟨ys++zs,fun p hp => List.mem_append.mpr ?_⟩
    by_cases hb : (run s i).board p = true
    · exact Or.inl (hy p hb)
    · exact Or.inr (hz p (by rw [hp];exact Ne.symm hb))

theorem outside_eight (s : State) (xs : List Point) :
    ∃ T, ∀ n ≥ T, ∀ ys : List Point,
      (∀ p, p ∉ xs → (run s n).board p = true → p ∈ ys) → 8 ≤ ys.length := by
  obtain ⟨_,h⟩ := seven_bound s xs
  obtain ⟨T,hT⟩ := eventual_avoid h
  exact ⟨T,fun n hn ys hy => Nat.lt_of_not_le fun hl => hT _ hn ⟨ys,hl,hy⟩⟩

private theorem choose_many (P : Point → Prop) (k : Nat)
    (h : ∀ ys : List Point, (∀ p, P p → p ∈ ys) → k ≤ ys.length) :
    ∃ ys : List Point, ys.Nodup ∧ ys.length = k ∧ ∀ p ∈ ys, P p := by
  induction k with
  | zero => exact ⟨[],by simp⟩
  | succ k ih =>
    obtain ⟨ys,hd,hl,hy⟩ := ih (fun zs hz => Nat.le_of_lt (h zs hz))
    have he : ∃ p, P p ∧ p ∉ ys := by
      apply Classical.byContradiction
      intro hn
      have hh := h ys fun p hp => Classical.byContradiction fun hm => hn ⟨p,hp,hm⟩
      omega
    obtain ⟨p,hp,hn⟩ := he
    refine ⟨p::ys,List.nodup_cons.mpr ⟨hn,hd⟩,by rw [List.length_cons,hl],fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact hy _ hq

theorem escaping_eight (s : State) (xs : List Point) :
    ∃ T, ∀ n ≥ T, ∃ ys : List Point, ys.Nodup ∧ ys.length = 8 ∧
      ∀ p ∈ ys, p ∉ xs ∧ (run s n).board p = true := by
  obtain ⟨T,hT⟩ := outside_eight s xs
  exact ⟨T,fun n hn => choose_many _ 8 (fun ys hy =>
    hT n hn ys (fun p hp hb => hy _ ⟨hp,hb⟩))⟩

theorem eventual_eight (s : State) :
    ∃ T, ∀ n ≥ T, ∀ ys : List Point,
      (∀ p, (run s n).board p = true → p ∈ ys) → 8 ≤ ys.length := by
  simpa using outside_eight s []

theorem Cluster.excess_eight {s : State} {k : Nat} (c : Cluster s k) :
    c.marks.length + 8 ≤ k := by
  obtain ⟨T,hT⟩ := escaping_eight s c.marks
  obtain ⟨n,hn,hs⟩ := c.often T
  obtain ⟨ys,hd,hl,hy⟩ := hT n hn
  have hu := List.nodup_append.mpr (show c.marks.Nodup ∧ ys.Nodup ∧
      ∀ p ∈ c.marks, ∀ q ∈ ys, p ≠ q from
    ⟨c.unique,hd,fun p hp q hq he => (hy q hq).1 (he ▸ hp)⟩)
  have hm := c.size hs hu (fun p hp =>
    (List.mem_append.mp hp).elim (c.marked n hs p) (fun he => (hy p he).2))
  rwa [List.length_append,hl] at hm

end LangtonsAnt.LowBlack
