/-
  Rank-one corridor, without a bound on the horizon or a support assumption.
  Compile against the public artifact/frontiers-2026-12-08/persist-c modules.
  The post-145 scratch modules are not prerequisites.  In particular the
  edge-revisit count is spelt out as N - EupTo s N, not a cell-revisit count.
-/
import r69_rank_defs

namespace LangtonsAnt.Round154

open LangtonsAnt.Round62 LangtonsAnt.Round64 LangtonsAnt.Round69

/-- Positions at times strictly below N are pairwise distinct. -/
def SimpleBefore (s : State) (N : Nat) : Prop :=
  ∀ i j : Nat, i < N → j < N → (run s i).pos = (run s j).pos → i = j

/-- Any already-used undirected edge is repeated in the *same* orientation. -/
theorem r154_repeat_arc (s : State) {n : Nat} (h : firstEdgeAt s n = false) :
    ∃ i, i < n ∧ arcAt s i = arcAt s n := by
  unfold firstEdgeAt at h
  rw [← List.not_any_eq_all_not] at h
  have hsome : (List.range n).any
      (fun i => decide (SameEdge (arcAt s i) (arcAt s n))) = true := by simpa using h
  obtain ⟨i, hi, hbad⟩ := List.any_eq_true.mp hsome
  have hse : SameEdge (arcAt s i) (arcAt s n) := of_decide_eq_true hbad
  refine ⟨i, List.mem_range.mp hi, ?_⟩
  rcases hse with hdir | hrev
  · exact hdir
  · exact (no_reverse_arc s (t1 := n) (u := (run s n).pos)
      (v := (run s (n+1)).pos) rfl ⟨i, hrev⟩).elim

/-- The added edge contributes to rank precisely when new with an old head. -/
theorem r154_rank_step (s : State) (n : Nat) :
    rUsedUpTo s (n + 1) = rUsedUpTo s n +
      (if (firstEdgeAt s n && !freshLand s n) = true then 1 else 0) := by
  rw [rUsedUpTo_eq_qUsed, rUsedUpTo_eq_qUsed]
  unfold qUsed
  rw [List.range_succ, List.countP_append, List.countP_singleton]

theorem r154_rank_le_step (s : State) (n : Nat) :
    rUsedUpTo s n ≤ rUsedUpTo s (n + 1) := by
  rw [r154_rank_step]
  exact Nat.le_add_right _ _

/-- Rank zero has not even repeated a vertex, including the final position. -/
theorem r154_rank_zero_simple (s : State) (n : Nat) (h : rUsedUpTo s n = 0) :
    SimpleBefore s (n + 1) := by
  induction n with
  | zero => intro i j hi hj _; omega
  | succ n ih =>
    have h0 : rUsedUpTo s n = 0 := Nat.eq_zero_of_le_zero
      (Nat.le_trans (r154_rank_le_step s n) (Nat.le_of_eq h))
    have hs := ih h0
    have hf : firstEdgeAt s n = true := by
      cases he : firstEdgeAt s n with
      | true => rfl
      | false =>
        obtain ⟨i, hi, ha⟩ := r154_repeat_arc s he
        have heq := hs i n (by omega) (by omega) (congrArg Prod.fst ha)
        omega
    have hland : freshLand s n = true := by
      rw [r154_rank_step, hf] at h
      cases hb : freshLand s n <;> simp_all only [Bool.not_false, Bool.and_true,
        ↓reduceIte, Nat.add_one_ne_zero]
    intro i j hi hj heq
    by_cases hi' : i < n + 1
    · by_cases hj' : j < n + 1
      · exact hs i j hi' hj' heq
      · have ej : j = n + 1 := by omega
        subst j
        exact (freshLand_imp_visited s hland hi' heq).elim
    · have ei : i = n + 1 := by omega
      subst i
      by_cases hj' : j < n + 1
      · exact (freshLand_imp_visited s hland hj' heq.symm).elim
      · omega

/-- Two repetitions cannot occur back-to-back at the first old source.
The head at n+1 was visited exactly once before: a previous occurrence of the
arc provides the visit, simplicity gives uniqueness below n, and the position
at n itself is different from its successor.  Equal incoming arcs force
equal directions there, so the single intervening flip forces a new exit. -/
theorem r154_no_double_from_simple (s : State) {n : Nat} (hs : SimpleBefore s n)
    (h : firstEdgeAt s n = false) : firstEdgeAt s (n + 1) = true := by
  obtain ⟨i, hi, ha⟩ := r154_repeat_arc s h
  have hx : (run s i).pos = (run s n).pos := congrArg Prod.fst ha
  have hy : (run s (i+1)).pos = (run s (n+1)).pos := congrArg Prod.snd ha
  have hne : (run s (i+1)).pos ≠ (run s n).pos :=
    hy ▸ freshLand_ne_self s n
  have hit : i+1 < n := by
    by_cases h' : i+1 < n
    · exact h'
    have e : i+1 = n := by omega
    exact (hne (congrArg (fun k => (run s k).pos) e)).elim
  have hunique : ∀ j, j < n + 1 → (run s j).pos = (run s (i+1)).pos → j = i+1 := by
    intro j hj heq
    by_cases hjn : j = n
    · subst j
      exact (hne heq.symm).elim
    · exact hs j (i+1) (by omega) hit heq
  have hd : (run s (i+1)).dir = (run s (n+1)).dir := by
    apply move_inj (run s i).pos
    calc
      _ = (run s (i+1)).pos := rfl
      _ = (run s (n+1)).pos := hy
      _ = move (run s i).pos (run s (n+1)).dir := by rw [hx]; rfl
  cases hnext : firstEdgeAt s (n+1) with
  | true => rfl
  | false =>
    obtain ⟨j, hj, hb⟩ := r154_repeat_arc s hnext
    have hj' : (run s j).pos = (run s (n+1)).pos := congrArg Prod.fst hb
    have ej := hunique j hj (hj'.trans hy.symm)
    subst j
    have hno : ∀ k, i+1 < k → k < n+1 → (run s k).pos ≠ (run s (i+1)).pos := by
      intro k hk hkn heq
      have := hunique k hkn heq
      omega
    exact (dir_ne_of_no_revisit s (by omega) hb hno hd).elim

/-- Main structural lemma. At rank at most one, every repeated edge starts
at the first repeated vertex. No edge from a later source can repeat. -/
theorem r154_repeat_is_first_old_source (s : State) (n : Nat)
    (hr : rUsedUpTo s n ≤ 1) (h : firstEdgeAt s n = false) :
    SimpleBefore s n := by
  induction n with
  | zero => intro i j hi; omega
  | succ n ih =>
    have hr' := Nat.le_trans (r154_rank_le_step s n) hr
    cases hf : firstEdgeAt s n with
    | true =>
      obtain ⟨i, hi, ha⟩ := r154_repeat_arc s h
      have hland : freshLand s n = false := by
        cases hl : freshLand s n with
        | false => rfl
        | true => exact (freshLand_imp_visited s hl hi (congrArg Prod.fst ha)).elim
      rw [r154_rank_step, hf, hland] at hr
      apply r154_rank_zero_simple
      simp at hr
      exact hr
    | false =>
      have hnew := r154_no_double_from_simple s (ih hr' hf) hf
      simp [h] at hnew

/-- The exclusion at the next edge applies to any prefix that has already
repeated an edge, not just at horizon ten. -/
theorem r154_next_firstEdge (s : State) (n : Nat) (hr : rUsedUpTo s n ≤ 1)
    (hrev : 0 < n - EupTo s n) : firstEdgeAt s n = true := by
  cases h : firstEdgeAt s n with
  | true => rfl
  | false =>
    have hs := r154_repeat_is_first_old_source s n hr h
    have he : ∀ i, i < n → firstEdgeAt s i = true := by
      intro i hi
      cases he' : firstEdgeAt s i with
      | true => rfl
      | false =>
        obtain ⟨j, hj, ha⟩ := r154_repeat_arc s he'
        have := hs j i (Nat.lt_trans hj hi) hi (congrArg Prod.fst ha)
        omega
    have hcount : EupTo s n = n := by
      unfold EupTo edgesUpTo
      rw [List.length_map, List.filter_eq_self.mpr, List.length_range]
      exact fun i hi => he i (List.mem_range.mp hi)
    omega

/-- Front C rank-one corridor, all horizons and all initial boards. -/
theorem r154_global_corridor (s : State) (n : Nat) (hr : rUsedUpTo s n ≤ 1) :
    n - EupTo s n ≤ 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hr' := Nat.le_trans (r154_rank_le_step s n) hr
    have hrev := ih hr'
    rw [EupTo_eq, List.range_succ, List.countP_append, List.countP_singleton]
    by_cases hpos : 0 < n - EupTo s n
    · have hf := r154_next_firstEdge s n hr' hpos
      rw [hf, ← EupTo_eq]
      simp only [↓reduceIte]
      omega
    · rw [← EupTo_eq]
      omega

/-- Explicitly spell out the undirected multiplicity using Round69's
`SameEdge`. No appeal to an unpublished module or an auxiliary oracle. -/
def edgeOccurrences (s : State) (n : Nat) (e : Point × Point) : Nat :=
  (List.range n).countP (fun i => decide (SameEdge (arcAt s i) e))

/-- The first traversal of a fixed edge is free; all remaining traversals
are paid for by the revisit counter. This lemma has no rank hypothesis. -/
theorem r154_edge_budget (s : State) (n : Nat) (e : Point × Point) :
    edgeOccurrences s n e ≤ n - EupTo s n + 1 := by
  induction n with
  | zero => simp [edgeOccurrences]
  | succ n ih =>
    have hstep : EupTo s (n+1) = EupTo s n + (if firstEdgeAt s n then 1 else 0) := by
      rw [EupTo_eq, List.range_succ, List.countP_append, List.countP_singleton, ← EupTo_eq]
    have hstep' : edgeOccurrences s (n+1) e = edgeOccurrences s n e +
        (if SameEdge (arcAt s n) e then 1 else 0) := by
      unfold edgeOccurrences
      simp only [List.range_succ, List.countP_append, List.countP_singleton, decide_eq_true_eq]
    rw [hstep, hstep']
    by_cases hnew : firstEdgeAt s n = true
    · by_cases he : SameEdge (arcAt s n) e
      · have hnone : edgeOccurrences s n e = 0 := by
          by_cases hp : 0 < edgeOccurrences s n e
          · obtain ⟨i, hi, hmatch⟩ := List.countP_pos_iff.mp hp
            exact (firstEdgeAt_spec s hnew (List.mem_range.mp hi)
              (sameEdge_trans (of_decide_eq_true hmatch) (sameEdge_symm he))).elim
          · omega
        simp only [he, hnew, ↓reduceIte]
        omega
      · simp only [he, hnew, ↓reduceIte]
        omega
    · have hbn : EupTo s n ≤ n := by
        rw [EupTo_eq]
        exact Nat.le_trans List.countP_le_length (Nat.le_of_eq List.length_range)
      rw [ite_eq_right hnew]
      split <;> omega

/-- Unconditional rank-one undirected multiplicity envelope; all edges. -/
theorem r154_rank_one_undirected (s : State) (n : Nat) (hr : rUsedUpTo s n ≤ 1)
    (u v : Point) : edgeOccurrences s n (u,v) ≤ 2 := by
  have := r154_edge_budget s n (u,v)
  have := r154_global_corridor s n hr
  omega

/-- The old graph-theoretic cycle hypothesis is not needed for the directed
bound once the rank of the actual window is at most one. -/
theorem r154_rank_one_directed (s : State) (n : Nat) (hr : rUsedUpTo s n ≤ 1)
    (a : Point × Point) : mult s n a ≤ 2 := by
  apply Nat.le_trans _ (r154_rank_one_undirected s n hr a.1 a.2)
  unfold mult occIdx edgeOccurrences
  rw [← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro i _ he
  exact decide_eq_true (Or.inl (of_decide_eq_true he))

/-- N = 11 step obstruction, as a direct instance of the symbolic result. -/
theorem r154_N11_first_edge (s : State) (hr : rUsedUpTo s 10 = 1)
    (hrev : 10 - EupTo s 10 = 1) : firstEdgeAt s 10 = true :=
  r154_next_firstEdge s 10 (Nat.le_of_eq hr) (by omega)

/-- The two black cells are (1,0) and (2,0); all other cells are white. -/
def sharpBoard : State :=
  ⟨fun p => decide (p = (1,0) ∨ p = (2,0)), (0,0), .north⟩

/-- A single realizable board inhabits the N=11 step premise and shows that
both global bounds, 1 and 2 respectively, are attained. -/
theorem r154_sharp_witness :
    rUsedUpTo sharpBoard 10 = 1 ∧ 10 - EupTo sharpBoard 10 = 1 ∧
    firstEdgeAt sharpBoard 10 = true ∧
    rUsedUpTo sharpBoard 11 = 1 ∧ 11 - EupTo sharpBoard 11 = 1 ∧
    edgeOccurrences sharpBoard 10 (arcAt sharpBoard 4) = 2 := by
  decide +kernel

end LangtonsAnt.Round154
#print axioms LangtonsAnt.Round154.r154_repeat_arc
#print axioms LangtonsAnt.Round154.r154_rank_step
#print axioms LangtonsAnt.Round154.r154_rank_le_step
#print axioms LangtonsAnt.Round154.r154_rank_zero_simple
#print axioms LangtonsAnt.Round154.r154_no_double_from_simple
#print axioms LangtonsAnt.Round154.r154_repeat_is_first_old_source
#print axioms LangtonsAnt.Round154.r154_next_firstEdge
#print axioms LangtonsAnt.Round154.r154_global_corridor
#print axioms LangtonsAnt.Round154.r154_edge_budget
#print axioms LangtonsAnt.Round154.r154_rank_one_undirected
#print axioms LangtonsAnt.Round154.r154_rank_one_directed
#print axioms LangtonsAnt.Round154.r154_N11_first_edge
#print axioms LangtonsAnt.Round154.r154_sharp_witness
