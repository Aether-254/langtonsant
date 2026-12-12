import ScaleFreeze

/-!
# Rank the discrepancies by distance from the current head

At an ordinary hit the i-th farthest mark lies within B^(degree (k-i)).
Otherwise there are i discrepancies frozen at that scale. The ordinary
case admits a list of marked points with total exponent at most quota k.
-/
namespace LangtonsAnt.Hamming.Scales

def quota : Nat → Nat
  | 0 => 0
  | k+1 => quota k + (if k < 4 then 1 else 1 + quota k / 2)

def degree (k : Nat) := if k < 4 then 1 else 1 + quota k / 2

theorem quota_step (k : Nat) : quota (k+1) = quota k + degree k := by
  rw [quota];rfl

theorem degree_pos (k : Nat) : 0 < degree k := by unfold degree;split <;> omega

theorem quota_mono {j k : Nat} (h : j ≤ k) : quota j ≤ quota k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [quota_step];omega

theorem degree_cap {j k : Nat} (hj : j < k) (hk : 4 ≤ k) : degree j ≤ quota k / 2 := by
  have h := quota_mono hk
  have h₄ : quota 4 = 4 := rfl
  have he := quota_mono hj
  rw [quota_step] at he
  by_cases hlt : j < 4
  · rw [degree,ite_eq_left hlt];omega
  · have := quota_mono (show 4 ≤ j by omega)
    rw [degree,ite_eq_right hlt] at he ⊢
    omega

abbrev Tag := Point × Nat

/-- A labeling by exponents. Membership describes *exactly* the
discrepancies, including on boards of infinite support. -/
def Labeled (c : Board) (k B : Nat) (u : State) : Prop :=
  ∃ zs : List Tag, zs.length ≤ k ∧ (zs.map Prod.snd).sum ≤ quota k ∧
    (∀ z ∈ zs, 0 < z.2 ∧ Near (B^z.2) z.1 u.pos) ∧
    ∀ q, q ∈ zs.map Prod.fst ↔ u.board q ≠ c q

private def dist (p q : Point) : Nat := max (q.1-p.1).natAbs (q.2-p.2).natAbs

private theorem near_iff {p q : Point} {L : Nat} : Near L q p ↔ dist p q ≤ L := by
  unfold Near dist;omega

private theorem sort_exact {c : Board} {u : State} {k : Nat} (h : Ball c k u) :
    ∃ xs : List Point, xs.Nodup ∧ xs.length ≤ k ∧
      xs.Pairwise (fun a b => dist u.pos b ≤ dist u.pos a) ∧
      ∀ p, p ∈ xs ↔ u.board p ≠ c p := by
  obtain ⟨ys,hl,hc⟩ := h
  have clean (ts : List Point) :
      ∃ xs : List Point, xs.Nodup ∧ ∀ p, p ∈ xs ↔ p ∈ ts ∧ u.board p ≠ c p := by
    induction ts with
    | nil => exact ⟨[],by simp⟩
    | cons q ts ih =>
      obtain ⟨xs,hd,hm⟩ := ih
      by_cases hq : u.board q ≠ c q
      · by_cases ht : q ∈ xs
        · refine ⟨xs,hd,fun p => ?_⟩
          by_cases he : p = q
          · subst p;simp [ht,hq]
          · simp [hm,he]
        · refine ⟨q::xs,List.nodup_cons.mpr ⟨ht,hd⟩,fun p => ?_⟩
          by_cases he : p = q
          · subst p;simp [hq]
          · simp [hm,he]
      · refine ⟨xs,hd,fun p => ?_⟩
        by_cases he : p = q
        · subst p;simp [hm,hq]
        · simp [hm,he]
  obtain ⟨xs,hd,hm⟩ := clean ys
  have hsub : xs ⊆ ys := fun p hp => ((hm p).mp hp).1
  let le := fun a b => decide (dist u.pos b ≤ dist u.pos a)
  refine ⟨xs.mergeSort le,(List.mergeSort_perm xs le).nodup_iff.mpr hd,
    by rw [List.length_mergeSort];exact Nat.le_trans (hd.length_le_of_subset hsub) hl,?_,?_⟩
  · apply List.Pairwise.imp (fun h => of_decide_eq_true h)
      (List.pairwise_mergeSort (le := le) ?_ ?_ xs)
    · simp only [le,decide_eq_true_eq];intros;omega
    · simp only [le,Bool.or_eq_true,decide_eq_true_eq];intros;omega
  · intro p
    rw [List.mem_mergeSort,hm]
    exact ⟨And.right,fun hp => ⟨hc p hp,hp⟩⟩

private def Within (B k : Nat) (p : Point) (xs : List Point) : Prop :=
  ∀ j < k, ∀ ys : List Point, ys.Nodup → ys ⊆ xs → ys.length = k-j →
    ∃ q ∈ ys, Near (B^degree j) q p

private theorem ranked {B k : Nat} {p : Point} {xs : List Point}
    (hd : xs.Nodup) (hl : xs.length ≤ k)
    (hs : xs.Pairwise (fun a b => dist p b ≤ dist p a)) (hw : Within B k p xs) :
    ∃ zs : List Tag, zs.map Prod.fst = xs ∧ (zs.map Prod.snd).sum ≤ quota k ∧
      ∀ z ∈ zs, 0 < z.2 ∧ Near (B^z.2) z.1 p := by
  induction xs generalizing k with
  | nil => exact ⟨[],by simp⟩
  | cons q xs ih =>
    rw [List.length_cons] at hl
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
      obtain ⟨hm,hs⟩ := List.pairwise_cons.mp hs
      have hq : Near (B^degree k) q p := by
        obtain ⟨a,ha,hh⟩ := hw k (by omega) [q] (by simp) (by simp) (by simp)
        exact List.mem_singleton.mp ha ▸ hh
      have hx : Within B k p xs := by
        intro j hj ys hy hsub he
        have hne : q ∉ ys := fun h => hn (hsub h)
        obtain ⟨a,ha,hh⟩ := hw j (by omega) (q::ys) (List.nodup_cons.mpr ⟨hne,hy⟩)
          (List.cons_subset_cons q hsub) (by rw [List.length_cons];omega)
        rcases List.mem_cons.mp ha with h | h
        · subst a
          obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp (show 0 < ys.length by omega)
          exact ⟨a,ha,near_iff.mpr (Nat.le_trans (hm _ (hsub ha)) (near_iff.mp hh))⟩
        · exact ⟨a,h,hh⟩
      obtain ⟨zs,he,hb,hz⟩ := ih hd (by omega : xs.length ≤ k) hs hx
      refine ⟨(q,degree k)::zs,by simp [he],?_,?_⟩
      · simp only [List.map_cons,List.sum_cons,quota_step];omega
      · intro z h
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨degree_pos _,hq⟩
        · exact hz _ h

theorem classify {c : Board} {k : Nat} {u : State} (h : Ball c k u) (B : Nat) :
    Labeled c k B u ∨ ∃ j ∈ List.range k, Far c k (k-j) (B^degree j) u := by
  obtain ⟨xs,hd,hl,hs,hm⟩ := sort_exact h
  by_cases hw : Within B k u.pos xs
  · obtain ⟨zs,he,hb,hz⟩ := ranked hd hl hs hw
    exact Or.inl ⟨zs,by rw [← he,List.length_map] at hl;exact hl,hb,hz,by rw [he];exact hm⟩
  · simp only [Within,Classical.not_forall] at hw
    obtain ⟨j,hj,ys,hy,hsub,he,hn⟩ := hw
    exact Or.inr ⟨j,List.mem_range.mpr hj,h,ys,hy,he,
      fun p hp => ⟨(hm _).mp (hsub hp),fun hh => hn ⟨p,hp,hh⟩⟩⟩

end LangtonsAnt.Hamming.Scales
