import ObliqueColumns

/-! Every east crossing spends r+1 units. Distinct crossing sites
have heights of one parity, so two adjacent source ranks can share
one slot. Count visits at either end of the edge. -/

namespace LangtonsAnt.Oblique
open DiagonalStrip EastExcursionReplay

variable {s : State} {r W i j : Nat} {f : Point → Nat} {X : Int}

theorem crossing_entry (h : Crossing X s i) : EastEntry s (X-1) i := by
  unfold Crossing East at h
  unfold EastEntry
  omega

theorem crossing_source (h : Crossing X s i) :
    (run s i).pos.1 = X-1 ∧ (run s (i+1)).pos = move (run s i).pos .east ∧
      weight (run s i).pos % 2 = axisParity s % 2 := by
  have he := crossing_entry h
  have hp := eastEntry_positions he
  refine ⟨hp.1, ?_, ?_⟩
  · change move (run s i).pos (run s (i+1)).dir = _
    rw [hp.2.2]
  · simpa using (eastEntry_parities (B := 0) he).1

theorem crossing_slot (h : Rank s r W f) (hi : Crossing X s i) :
    f (run s i).pos + r + 1 ≤ f (run s (i+1)).pos := by
  have he := (crossing_source hi).2.1
  rw [he]
  exact east_rank h _ (seen_at _ i) ⟨i+1,he⟩

theorem same_slot (h : Rank s r W f) (hi : Crossing X s i) (hj : Crossing X s j)
    (he : f (run s i).pos / 2 = f (run s j).pos / 2) :
    (run s i).pos = (run s j).pos := by
  obtain ⟨hi',_,hpi⟩ := crossing_source hi
  obtain ⟨hj',_,hpj⟩ := crossing_source hj
  unfold weight at hpi hpj
  apply Prod.ext (hi'.trans hj'.symm)
  rcases Int.le_total (run s i).pos.2 (run s j).pos.2 with hy | hy
  · have hm := h.raises _ _ (seen_at s i) (seen_at s j) ⟨by omega,hy⟩
    unfold cost at hm
    rw [hi',hj'] at hm
    omega
  · have hm := h.raises _ _ (seen_at s j) (seen_at s i) ⟨by omega,hy⟩
    unfold cost at hm
    rw [hi',hj'] at hm
    omega

theorem quota_succ (r k : Nat) : quota r k ≤ quota r (k+1) := by
  rw [quota]
  omega

theorem quota_mono (r : Nat) {a b : Nat} (h : a ≤ b) : quota r a ≤ quota r b := by
  obtain ⟨m,rfl⟩ := Nat.le.dest h
  induction m with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans (ih (by omega)) (quota_succ _ _)

def slots (r W : Nat) := (W-r+1)/2

def slotDepth (r W k : Nat) := min (min (2*k+1) (W-r-1-2*k)) ((W-r-1)/2)

def slotCap (r W k : Nat) := quota r (slotDepth r W k)

def entryCap (r W : Nat) := ((List.range (slots r W)).map (slotCap r W)).sum

theorem entry_bound (h : Rank s r W f) (X : Int) (n : Nat) :
    (eastEntries X s n).length ≤ entryCap r W := by
  let bin := fun k : Nat => (eastEntries X s n).filter (fun i => f (run s i).pos / 2 == k)
  have hs : eastEntries X s n ⊆ (List.range (slots r W)).flatMap bin := by
    intro i hi
    have hb := h.bounded _ (seen_at s (i+1))
    have hl := crossing_slot h (mem_eastEntries.mp hi).2
    exact List.mem_flatMap.mpr ⟨f (run s i).pos/2, List.mem_range.mpr (by unfold slots; omega),
      List.mem_filter.mpr ⟨hi,beq_self_eq_true _⟩⟩
  have hd : (eastEntries X s n).Nodup := List.filter_sublist.nodup List.nodup_range
  refine Nat.le_trans (hd.length_le_of_subset hs) ?_
  apply length_map_sum
  intro k _
  by_cases ha : ∃ t, t ∈ bin k
  · obtain ⟨t,ht⟩ := ha
    obtain ⟨ht,hk⟩ := List.mem_filter.mp ht
    have he : f (run s t).pos/2 = k := eq_of_beq hk
    have hc := (mem_eastEntries.mp ht).2
    have hb (i : Nat) (hi : i ∈ bin k) :
        i < n ∧ (run s i).pos = (run s t).pos ∧ (run s (i+1)).pos = (run s (t+1)).pos := by
      obtain ⟨hi,hf⟩ := List.mem_filter.mp hi
      obtain ⟨hn,hx⟩ := mem_eastEntries.mp hi
      have hp := same_slot h hx hc ((eq_of_beq hf).trans he.symm)
      exact ⟨hn,hp,by rw [(crossing_source hx).2.1, (crossing_source hc).2.1, hp]⟩
    have hn : (bin k).Nodup := List.filter_sublist.nodup hd
    unfold slotCap
    by_cases hl : f (run s t).pos ≤ slotDepth r W k
    · have hsub : bin k ⊆ visitTimes s (run s t).pos n := fun i hi =>
        mem_visitTimes.mpr ⟨(hb i hi).1,(hb i hi).2.1⟩
      exact Nat.le_trans (hn.length_le_of_subset hsub)
        (Nat.le_trans (lower_visits h _ _) (quota_mono r hl))
    · have hsub : (bin k).map Nat.succ ⊆ visitTimes s (run s (t+1)).pos (n+1) := by
        intro i hi
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
        exact mem_visitTimes.mpr ⟨Nat.succ_lt_succ (hb j hj).1,(hb j hj).2.2⟩
      have hn' : ((bin k).map Nat.succ).Nodup :=
        List.nodup_iff_pairwise_ne.mpr ((List.nodup_iff_pairwise_ne.mp hn).map Nat.succ
          (fun _ _ hh he => hh (Nat.succ.inj he)))
      have hh := hn'.length_le_of_subset hsub
      rw [List.length_map] at hh
      have hr := crossing_slot h hc
      exact Nat.le_trans hh (upper_visits h _ _ (by unfold slotDepth at hl ⊢; omega) _)
  · have he : bin k = [] := List.eq_nil_iff_forall_not_mem.mpr (fun t ht => ha ⟨t,ht⟩)
    simp [he]

end LangtonsAnt.Oblique
