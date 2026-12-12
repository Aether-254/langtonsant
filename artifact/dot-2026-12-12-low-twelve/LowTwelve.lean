import FrontierCharge

/-!
# A pointwise twelve-mark floor outside each fixed finite set

The fresh-frontier principle is stated at arbitrary depth and cost.
The unconditional instance here uses depth two and cost six.
-/
namespace LangtonsAnt.VirginCorner
open LowBlack BoardTrace

theorem Charge.cover {d m : Nat} (h : Charge d m) (s : State) (xs : List Point) :
    ∃ T, ∀ n ≥ T, ∀ ys : List Point,
      (∀ p, p ∉ xs → (run s n).board p = true → p ∈ ys) → 2*m ≤ ys.length := by
  by_cases hf : FiniteSupport s.board
  · obtain ⟨D,hD⟩ := bounded_heads hf (xs.length+2*m)
    obtain ⟨zs,hz⟩ := hf
    obtain ⟨R,hR⟩ := radius_list (s.pos :: (zs ++ xs ++ square D))
    have hs : Small R s.pos := hR _ (by simp)
    have hb (p : Point) (hp : s.board p = true) : Small R p := hR _ (by simp [hz p hp])
    have hx (p : Point) (hp : p ∈ xs) : Small R p := hR _ (by simp [hp])
    obtain ⟨T,hT⟩ := h.late hs hb
    refine ⟨T,fun n hn ys hy => ?_⟩
    by_cases hl : ys.length ≤ 2*m
    · have hu : Few (run s n) (xs.length+2*m) := by
        refine ⟨xs++ys,by rw [List.length_append];omega,fun p hp => ?_⟩
        by_cases he : p ∈ xs
        · exact List.mem_append.mpr (Or.inl he)
        · exact List.mem_append.mpr (Or.inr (hy p he hp))
      obtain ⟨us,hd,hu',hm⟩ := hT n hn (hR _ (by simp [hD n hu]))
      have he : us ⊆ ys := fun p hp => hy p (fun hg => (hm p hp).1 (hx p hg)) (hm p hp).2
      exact Nat.le_trans hu' (hd.length_le_of_subset he)
    · omega
  · refine ⟨0,fun n _ ys hy => ?_⟩
    obtain ⟨zs,_,hz⟩ := run_cover s n
    exfalso
    apply hf
    refine ⟨xs++(ys++zs),fun p hp => List.mem_append.mpr ?_⟩
    by_cases he : p ∈ xs
    · exact Or.inl he
    · right
      apply List.mem_append.mpr
      by_cases hb : (run s n).board p = true
      · exact Or.inl (hy p he hb)
      · exact Or.inr (hz p (by rw [hp];exact Ne.symm hb))

theorem choose_distinct (P : Point → Prop) (k : Nat)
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

theorem Charge.escape {d m : Nat} (h : Charge d m) (s : State) (xs : List Point) :
    ∃ T, ∀ n ≥ T, ∃ ys : List Point, ys.Nodup ∧ ys.length = 2*m ∧
      ∀ p ∈ ys, p ∉ xs ∧ (run s n).board p = true := by
  obtain ⟨T,hT⟩ := h.cover s xs
  exact ⟨T,fun n hn => choose_distinct _ _ (fun ys hy =>
    hT n hn ys (fun p hp hb => hy _ ⟨hp,hb⟩))⟩

theorem Charge.excess {d m : Nat} (h : Charge d m) {s : State} {k : Nat}
    (c : Cluster s k) : c.marks.length + 2*m ≤ k := by
  obtain ⟨T,hT⟩ := h.escape s c.marks
  obtain ⟨n,hn,hs⟩ := c.often T
  obtain ⟨ys,hd,hl,hy⟩ := hT n hn
  have hu := List.nodup_append.mpr (show c.marks.Nodup ∧ ys.Nodup ∧
      ∀ p ∈ c.marks, ∀ q ∈ ys, p ≠ q from
    ⟨c.unique,hd,fun p hp q hq he => (hy q hq).1 (he ▸ hp)⟩)
  have hm := c.size hs hu (fun p hp =>
    (List.mem_append.mp hp).elim (c.marked n hs p) (fun he => (hy _ he).2))
  rwa [List.length_append,hl] at hm

/-- Sufficient local criterion only. Unbounded charges are not assumed
by any of the unconditional numerical results. -/
theorem divergence_of_unbounded_charge (h : ∀ m, ∃ d, Charge d m) (s : State)
    (xs : List Point) (k : Nat) :
    ∃ T, ∀ n ≥ T, ∀ ys : List Point,
      (∀ p, p ∉ xs → (run s n).board p = true → p ∈ ys) → k ≤ ys.length := by
  obtain ⟨_,hc⟩ := h k
  obtain ⟨T,hT⟩ := hc.cover s xs
  exact ⟨T,fun n hn ys hy => Nat.le_trans (by omega : k ≤ 2*k) (hT n hn ys hy)⟩

end LangtonsAnt.VirginCorner
namespace LangtonsAnt.LowBlack
open VirginCorner

theorem outside_twelve (s : State) (xs : List Point) :
    ∃ T, ∀ n ≥ T, ∀ ys : List Point,
      (∀ p, p ∉ xs → (run s n).board p = true → p ∈ ys) → 12 ≤ ys.length :=
  six_charge.cover s xs

theorem escaping_twelve (s : State) (xs : List Point) :
    ∃ T, ∀ n ≥ T, ∃ ys : List Point, ys.Nodup ∧ ys.length = 12 ∧
      ∀ p ∈ ys, p ∉ xs ∧ (run s n).board p = true :=
  six_charge.escape s xs

theorem eventual_twelve (s : State) :
    ∃ T, ∀ n ≥ T, ∀ ys : List Point,
      (∀ p, (run s n).board p = true → p ∈ ys) → 12 ≤ ys.length := by
  simpa using outside_twelve s []

theorem Cluster.excess_twelve {s : State} {k : Nat} (c : Cluster s k) :
    c.marks.length + 12 ≤ k := six_charge.excess c

end LangtonsAnt.LowBlack
