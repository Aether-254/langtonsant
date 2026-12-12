import ObliqueVisits

/-! Uniform column bounds without a common row of origin. -/

namespace LangtonsAnt.Oblique
open DiagonalStrip EastExcursionReplay

variable {s : State} {r W : Nat} {f : Point → Nat}

theorem Rank.column_injective (h : Rank s r W f) {p q : Point}
    (hp : seen s p) (hq : seen s q) (hx : p.1 = q.1) (he : f p = f q) : p = q := by
  apply Prod.ext hx
  rcases Int.le_total p.2 q.2 with hl | hl
  · have hb := h.raises p q hp hq ⟨Int.le_of_eq hx,hl⟩
    unfold cost at hb
    rw [hx] at hb
    omega
  · have hb := h.raises q p hq hp ⟨Int.le_of_eq hx.symm,hl⟩
    unfold cost at hb
    rw [hx] at hb
    omega

theorem length_map_sum {α β : Type} (xs : List α) (g : α → List β)
    (b : α → Nat) (hg : ∀ a ∈ xs, (g a).length ≤ b a) :
    (xs.flatMap g).length ≤ (xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hg a (by simp)
    have hs := ih (fun x hx => hg x (by simp [hx]))
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    omega

def columnCap (r W : Nat) :=
  ((List.range (W+1)).map (fun j => quota r (min j (W-j)))).sum

theorem column_bound (h : Rank s r W f) (x : Int) (n : Nat) :
    (columnTimes s x n).length ≤ columnCap r W := by
  let slice := fun j : Nat => (columnTimes s x n).filter (fun i => f (run s i).pos == j)
  have hs : columnTimes s x n ⊆ (List.range (W+1)).flatMap slice := by
    intro t ht
    have hb := h.bounded _ (seen_at s t)
    exact List.mem_flatMap.mpr ⟨f (run s t).pos, List.mem_range.mpr (by omega),
      List.mem_filter.mpr ⟨ht,beq_self_eq_true _⟩⟩
  have hd : (columnTimes s x n).Nodup := List.filter_sublist.nodup List.nodup_range
  refine Nat.le_trans (hd.length_le_of_subset hs) ?_
  apply length_map_sum
  intro j _
  by_cases ha : ∃ t, t ∈ slice j
  · obtain ⟨t,ht⟩ := ha
    obtain ⟨ht,hj⟩ := List.mem_filter.mp ht
    have he : f (run s t).pos = j := eq_of_beq hj
    have hsub : slice j ⊆ visitTimes s (run s t).pos n := by
      intro i hi
      obtain ⟨hi,hf⟩ := List.mem_filter.mp hi
      obtain ⟨hn,hx⟩ := mem_columnTimes.mp hi
      apply mem_visitTimes.mpr
      exact ⟨hn, h.column_injective (seen_at _ i) (seen_at _ t)
        (hx.trans (mem_columnTimes.mp ht).2.symm) ((eq_of_beq hf).trans he.symm)⟩
    have hn : (slice j).Nodup := List.filter_sublist.nodup hd
    refine Nat.le_trans (hn.length_le_of_subset hsub) ?_
    rw [← he]
    exact two_wall_visits h _ _
  · have he : slice j = [] := List.eq_nil_iff_forall_not_mem.mpr (fun t ht => ha ⟨t,ht⟩)
    simp [he]

theorem Cone.columns (h : Cone s r W) (x : Int) (n : Nat) :
    (columnTimes s x n).length ≤ columnCap r W := by
  obtain ⟨_,hf⟩ := h.rank
  exact column_bound hf x n

theorem Cone.avoided (h : Cone s r W) (x : Int) :
    ∃ N, ∀ t, N ≤ t → (run s t).pos.1 ≠ x := by
  obtain ⟨N,hN⟩ := eventually_false_of_count_bound (fun i => decide ((run s i).pos.1 = x))
    (columnCap r W) (h.columns x)
  exact ⟨N, fun t ht => of_decide_eq_false (hN t ht)⟩

theorem Cone.not_trapped (h : Cone s r W) (L U : Int) (T : Nat)
    (hx : ∀ t, T ≤ t → L ≤ (run s t).pos.1 ∧ (run s t).pos.1 ≤ U) : False := by
  have he (m : Nat) : ∃ N, ∀ i, N ≤ i → ¬ (L ≤ (run s i).pos.1 ∧ (run s i).pos.1 < L+m) := by
    induction m with
    | zero => exact ⟨0,fun _ _ => by omega⟩
    | succ m ih =>
      obtain ⟨N,hN⟩ := ih
      obtain ⟨M,hM⟩ := h.avoided (L+m)
      exact ⟨N+M,fun i hi => by
        have ha := hN i (by omega)
        have hb := hM i (by omega)
        omega⟩
  obtain ⟨N,hN⟩ := he ((U-L).toNat+1)
  have ha := hx (N+T) (by omega)
  exact hN (N+T) (by omega) (by omega)

theorem Cone.escapes (h : Cone s r W) : EscapesEast s ∨ EscapesWest s := by
  have hside (x : Int) := column_eventual_side s x (h.avoided x)
  rcases hside 0 with ⟨N,hN⟩ | ⟨N,hN⟩
  · right
    intro x
    rcases hside x with hh | ⟨M,hM⟩
    · exact hh
    · exfalso
      apply h.not_trapped x 0 (N+M)
      intro t ht
      exact ⟨Int.le_of_lt (hM t (by omega)), Int.le_of_lt (hN t (by omega))⟩
  · left
    intro x
    rcases hside x with ⟨M,hM⟩ | hh
    · exfalso
      apply h.not_trapped 0 x (N+M)
      intro t ht
      exact ⟨Int.le_of_lt (hN t (by omega)), Int.le_of_lt (hM t (by omega))⟩
    · exact hh

end LangtonsAnt.Oblique
