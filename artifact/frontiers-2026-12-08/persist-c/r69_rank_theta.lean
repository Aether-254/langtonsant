/-
  r69_rank_theta.lean -- Round 69 (track C), part 4: the theta instantiation and
  the composition with Round 68.

  Here we

  * build the theta vertex and edge lists
    `thetaVertList` (`L1 + L2 + 2` cells) and `thetaEdgeList` (`L1 + L2 + 3`
    undirected edges: two chains plus the chord), with their deduplication
    (`Nodup`, pairwise `¬SameEdge`) and length facts, and the translation
    between list membership and the `Theta` predicate of Round 67;
  * instantiate the gate `rank_ge_three_of_reentry` with the theta core;
  * derive the **dynamic one-way door** from `rUsedUpTo s N <= 2` (given that
    the ant starts inside the theta);
  * compose everything with `Round68Theta.mult_le_three_of_theta_escape_bounded`.

  Pure Lean 4 core; no Mathlib, no `sorry`, no `native_decide`.
-/
import r69_rank_gate

namespace LangtonsAnt.Round69

open LangtonsAnt
open LangtonsAnt.Round62
open LangtonsAnt.Round63
open LangtonsAnt.Round64
open LangtonsAnt.Round67
open LangtonsAnt.Round68
open Classical

/-! ## 1. The theta vertex and edge lists -/

/-- The theta cells: `w1 0, ..., w1 (L1+1)` together with `w2 1, ..., w2 L2`. -/
def thetaVertList (w1 w2 : Nat → Point) (L1 L2 : Nat) : List Point :=
  ((List.range (L1 + 2)).map (fun i => w1 i)) ++ ((List.range L2).map (fun j => w2 (j + 1)))

/-- The theta edges: the two chains and the chord `{u,v}`. -/
def thetaEdgeList (w1 w2 : Nat → Point) (L1 L2 : Nat) : List (Point × Point) :=
  ((List.range (L1 + 1)).map (fun i => (w1 i, w1 (i + 1))))
    ++ (((List.range (L2 + 1)).map (fun j => (w2 j, w2 (j + 1))))
      ++ [(w1 (L1 + 1), w1 0)])

theorem thetaVertList_length (w1 w2 : Nat → Point) (L1 L2 : Nat) :
    (thetaVertList w1 w2 L1 L2).length = L1 + L2 + 2 := by
  unfold thetaVertList
  rw [List.length_append, List.length_map, List.length_map, List.length_range,
    List.length_range]
  omega

theorem thetaEdgeList_length (w1 w2 : Nat → Point) (L1 L2 : Nat) :
    (thetaEdgeList w1 w2 L1 L2).length = L1 + L2 + 3 := by
  unfold thetaEdgeList
  rw [List.length_append, List.length_append, List.length_map, List.length_map,
    List.length_range, List.length_range]
  simp
  omega

/-- The image of `List.range n` under an injective map is deduplicated. -/
theorem nodup_map_range {β : Type} {f : Nat → β} {n : Nat}
    (h : ∀ i j, i < n → j < n → f i = f j → i = j) : ((List.range n).map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  have hi' : (List.range n)[i] = i := List.getElem_range hi
  have hj' : (List.range n)[j] = j := List.getElem_range hj
  rw [hi', hj'] at heq
  have hiN : i < n := by have h := hi; rwa [List.length_range] at h
  have hjN : j < n := by have h := hj; rwa [List.length_range] at h
  exact absurd (h i j hiN hjN heq) (by omega)

/-! ## 2. Membership in the theta vertex list -/

theorem mem_thetaVertList_of_theta {w1 w2 : Nat → Point} {L1 L2 : Nat}
    (h10 : w1 0 = w2 0) (h1u : w1 (L1 + 1) = w2 (L2 + 1)) {x : Point}
    (h : Theta w1 w2 L1 L2 x) : x ∈ thetaVertList w1 w2 L1 L2 := by
  rcases h with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
  · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr
      ⟨i, List.mem_range.mpr (by omega), rfl⟩))
  · rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0
      rw [← h10]
      exact List.mem_append.mpr (Or.inl (List.mem_map.mpr
        ⟨0, List.mem_range.mpr (by omega), rfl⟩))
    · rcases Nat.lt_or_ge j (L2 + 1) with hjlt | hjge
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
          ⟨j - 1, List.mem_range.mpr (by omega),
            by rw [show j - 1 + 1 = j from by omega]⟩))
      · have hje : j = L2 + 1 := by omega
        rw [hje, ← h1u]
        exact List.mem_append.mpr (Or.inl (List.mem_map.mpr
          ⟨L1 + 1, List.mem_range.mpr (by omega), rfl⟩))

theorem theta_of_mem_thetaVertList {w1 w2 : Nat → Point} {L1 L2 : Nat} {x : Point}
    (h : x ∈ thetaVertList w1 w2 L1 L2) : Theta w1 w2 L1 L2 x := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact theta_left (by have := List.mem_range.mp hi; omega)
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    refine theta_right ?_
    have := List.mem_range.mp hk
    omega

theorem mem_thetaVertList_iff {w1 w2 : Nat → Point} {L1 L2 : Nat}
    (h10 : w1 0 = w2 0) (h1u : w1 (L1 + 1) = w2 (L2 + 1)) {x : Point} :
    x ∈ thetaVertList w1 w2 L1 L2 ↔ Theta w1 w2 L1 L2 x :=
  ⟨theta_of_mem_thetaVertList, mem_thetaVertList_of_theta h10 h1u⟩

/-! ## 3. Deduplication of the theta lists -/

/-- The theta cells are deduplicated when the chains share only their ends. -/
theorem thetaVertList_nodup {w1 w2 : Nat → Point} {L1 L2 : Nat}
    (hinj1 : ∀ i j, i ≤ L1 + 1 → j ≤ L1 + 1 → w1 i = w1 j → i = j)
    (hinj2 : ∀ i j, i ≤ L2 + 1 → j ≤ L2 + 1 → w2 i = w2 j → i = j)
    (hcross : ∀ i, i ≤ L1 + 1 → ∀ j, j ≤ L2 + 1 → w1 i = w2 j →
      (i = 0 ∧ j = 0) ∨ (i = L1 + 1 ∧ j = L2 + 1)) :
    (thetaVertList w1 w2 L1 L2).Nodup := by
  unfold thetaVertList
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · refine nodup_map_range ?_
    intro i j hi hj heq
    exact hinj1 i j (by omega) (by omega) heq
  · refine nodup_map_range ?_
    intro i j hi hj heq
    have h1 : i + 1 ≤ L2 + 1 := by omega
    have h2 : j + 1 ≤ L2 + 1 := by omega
    have := hinj2 (i + 1) (j + 1) h1 h2 heq
    omega
  · intro a ha b hb heq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
    have hiL : i ≤ L1 + 1 := by have := List.mem_range.mp hi; omega
    have hkL : k + 1 ≤ L2 + 1 := by have := List.mem_range.mp hk; omega
    have hklt : k < L2 := List.mem_range.mp hk
    rcases hcross i hiL (k + 1) hkL heq with ⟨-, h⟩ | ⟨-, h⟩
    · omega
    · omega

/-! ## 4. Pairwise distinctness of the theta edges -/

theorem chain_edges_pairwise {w : Nat → Point} {n : Nat}
    (hinj : ∀ i j, i ≤ n → j ≤ n → w i = w j → i = j) :
    ((List.range n).map (fun i => (w i, w (i + 1)))).Pairwise (fun a b => ¬ SameEdge a b) := by
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hij hse
  have hiN : i < n := by have h := hi; rwa [List.length_range] at h
  have hjN : j < n := by have h := hj; rwa [List.length_range] at h
  have hi' : (List.range n)[i] = i := List.getElem_range hi
  have hj' : (List.range n)[j] = j := List.getElem_range hj
  rw [hi', hj'] at hse
  rw [sameEdge_iff] at hse
  rcases hse with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have e1' : w i = w j := e1
    exact absurd (hinj i j (by omega) (by omega) e1') (by omega)
  · have e1' : w i = w (j + 1) := e1
    have e2' : w (i + 1) = w j := e2
    have h1 := hinj i (j + 1) (by omega) (by omega) e1'
    have h2 := hinj (i + 1) j (by omega) (by omega) e2'
    omega

/-- A chain-1 edge is never the chord. -/
theorem chain1_vs_chord {w1 : Nat → Point} {L1 : Nat}
    (hinj1 : ∀ i j, i ≤ L1 + 1 → j ≤ L1 + 1 → w1 i = w1 j → i = j)
    (hL1 : 1 ≤ L1) {i : Nat} (hi : i < L1 + 1) :
    ¬ SameEdge (w1 i, w1 (i + 1)) (w1 (L1 + 1), w1 0) := by
  intro hse
  rw [sameEdge_iff] at hse
  rcases hse with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have e1' : w1 i = w1 (L1 + 1) := e1
    have := hinj1 i (L1 + 1) (by omega) (by omega) e1'
    omega
  · have e1' : w1 i = w1 0 := e1
    have e2' : w1 (i + 1) = w1 (L1 + 1) := e2
    have h1 := hinj1 i 0 (by omega) (by omega) e1'
    have h2 := hinj1 (i + 1) (L1 + 1) (by omega) (by omega) e2'
    omega

/-- A chain-2 edge is never the chord. -/
theorem chain2_vs_chord {w1 w2 : Nat → Point} {L1 L2 : Nat}
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2)
    (hcross : ∀ i, i ≤ L1 + 1 → ∀ j, j ≤ L2 + 1 → w1 i = w2 j →
      (i = 0 ∧ j = 0) ∨ (i = L1 + 1 ∧ j = L2 + 1))
    {j : Nat} (hj : j < L2 + 1) :
    ¬ SameEdge (w2 j, w2 (j + 1)) (w1 (L1 + 1), w1 0) := by
  intro hse
  rw [sameEdge_iff] at hse
  rcases hse with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have e1' : w2 j = w1 (L1 + 1) := e1
    have hc := hcross (L1 + 1) (by omega) j (by omega) e1'.symm
    rcases hc with ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · omega
  · have e1' : w2 j = w1 0 := e1
    have e2' : w2 (j + 1) = w1 (L1 + 1) := e2
    have hc1 := hcross 0 (by omega) j (by omega) e1'.symm
    have hc2 := hcross (L1 + 1) (by omega) (j + 1) (by omega) e2'.symm
    rcases hc1 with ⟨-, h1⟩ | ⟨h1, -⟩
    · rcases hc2 with ⟨-, h2⟩ | ⟨-, h2⟩
      · omega
      · omega
    · omega

/-- A chain-1 edge is never a chain-2 edge. -/
theorem chain1_vs_chain2 {w1 w2 : Nat → Point} {L1 L2 : Nat}
    (hcross : ∀ i, i ≤ L1 + 1 → ∀ j, j ≤ L2 + 1 → w1 i = w2 j →
      (i = 0 ∧ j = 0) ∨ (i = L1 + 1 ∧ j = L2 + 1))
    (hdisj2 : ∀ j, j ≤ L2 + 1 → w2 j ≠ w1 1)
    {i j : Nat} (hi : i < L1 + 1) (hj : j < L2 + 1) :
    ¬ SameEdge (w1 i, w1 (i + 1)) (w2 j, w2 (j + 1)) := by
  intro hse
  rw [sameEdge_iff] at hse
  rcases hse with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have e1' : w1 i = w2 j := e1
    have hc := hcross i (by omega) j (by omega) e1'
    rcases hc with ⟨h1, h2⟩ | ⟨h1, -⟩
    · have e2' : w1 (i + 1) = w2 (j + 1) := e2
      rw [h1, h2] at e2'
      exact hdisj2 1 (by omega) e2'.symm
    · omega
  · have e1' : w1 i = w2 (j + 1) := e1
    have hc := hcross i (by omega) (j + 1) (by omega) e1'
    rcases hc with ⟨-, h⟩ | ⟨h, -⟩
    · omega
    · omega

/-- The theta edges are pairwise distinct. -/
theorem thetaEdgeList_pairwise {w1 w2 : Nat → Point} {L1 L2 : Nat}
    (hinj1 : ∀ i j, i ≤ L1 + 1 → j ≤ L1 + 1 → w1 i = w1 j → i = j)
    (hinj2 : ∀ i j, i ≤ L2 + 1 → j ≤ L2 + 1 → w2 i = w2 j → i = j)
    (hcross : ∀ i, i ≤ L1 + 1 → ∀ j, j ≤ L2 + 1 → w1 i = w2 j →
      (i = 0 ∧ j = 0) ∨ (i = L1 + 1 ∧ j = L2 + 1))
    (hdisj2 : ∀ j, j ≤ L2 + 1 → w2 j ≠ w1 1)
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2) :
    (thetaEdgeList w1 w2 L1 L2).Pairwise (fun a b => ¬ SameEdge a b) := by
  unfold thetaEdgeList
  refine pairwise_append_of ?_ ?_ ?_
  · exact chain_edges_pairwise (fun i j hi hj => hinj1 i j (by omega) (by omega))
  · refine pairwise_append_of ?_ ?_ ?_
    · exact chain_edges_pairwise (fun i j hi hj => hinj2 i j (by omega) (by omega))
    · exact List.Pairwise.cons (fun a' ha' => absurd ha' List.not_mem_nil) List.Pairwise.nil
    · intro a ha b hb
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      have hbc : b = (w1 (L1 + 1), w1 0) := mem_singleton_eq hb
      rw [hbc]
      exact chain2_vs_chord hL1 hL2 hcross (List.mem_range.mp hj)
  · intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hiN : i < L1 + 1 := List.mem_range.mp hi
    rcases List.mem_append.mp hb with h | h
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      exact chain1_vs_chain2 hcross hdisj2 hiN (List.mem_range.mp hj)
    · have hbc : b = (w1 (L1 + 1), w1 0) := mem_singleton_eq h
      rw [hbc]
      exact chain1_vs_chord (w1 := w1) hinj1 hL1 hiN

/-! ## 5. Endpoints, membership and visits -/

theorem chain1Edge_mem {w1 w2 : Nat → Point} {L1 L2 : Nat} {k : Nat}
    (hk : k < L1 + 1) :
    (w1 k, w1 (k + 1)) ∈ thetaEdgeList w1 w2 L1 L2 :=
  List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))

theorem chain2Edge_mem {w1 w2 : Nat → Point} {L1 L2 : Nat} {j : Nat}
    (hj : j < L2 + 1) :
    (w2 j, w2 (j + 1)) ∈ thetaEdgeList w1 w2 L1 L2 :=
  List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl
    (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))))

theorem chord_mem {w1 w2 : Nat → Point} {L1 L2 : Nat} :
    (w1 (L1 + 1), w1 0) ∈ thetaEdgeList w1 w2 L1 L2 :=
  List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_cons_self))))

theorem w1_mem_thetaVertList {w1 w2 : Nat → Point} {L1 L2 : Nat} {i : Nat}
    (hi : i ≤ L1 + 1) : w1 i ∈ thetaVertList w1 w2 L1 L2 :=
  List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩))

theorem w2_succ_mem_thetaVertList {w1 w2 : Nat → Point} {L1 L2 : Nat} {k : Nat}
    (hk : k < L2) : w2 (k + 1) ∈ thetaVertList w1 w2 L1 L2 :=
  List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))

theorem thetaEdgeList_inW {w1 w2 : Nat → Point} {L1 L2 : Nat}
    (h10 : w1 0 = w2 0) (h1u : w1 (L1 + 1) = w2 (L2 + 1)) (hL1 : 1 ≤ L1) :
    ∀ e ∈ thetaEdgeList w1 w2 L1 L2,
      e.1 ∈ thetaVertList w1 w2 L1 L2 ∧ e.2 ∈ thetaVertList w1 w2 L1 L2 := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    have hkL : k < L1 + 1 := List.mem_range.mp hk
    exact ⟨w1_mem_thetaVertList (by omega), w1_mem_thetaVertList (by omega)⟩
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      have hjL : j < L2 + 1 := List.mem_range.mp hj
      refine ⟨?_, ?_⟩
      · rcases Nat.eq_zero_or_pos j with hj0 | hjpos
        · have h1 : (w2 0, w2 (0 + 1)).1 = w1 0 := by
            show w2 0 = w1 0
            rw [h10]
          rw [hj0, h1]
          exact w1_mem_thetaVertList (by omega)
        · obtain ⟨k, hk⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
          rw [hk]
          exact w2_succ_mem_thetaVertList (by omega)
      · rcases Nat.lt_or_ge (j + 1) (L2 + 1) with hlt' | hge'
        · obtain ⟨k, hk⟩ : ∃ k, j + 1 = k + 1 := ⟨j, rfl⟩
          rw [hk]
          exact w2_succ_mem_thetaVertList (by omega)
        · have hje : j + 1 = L2 + 1 := by omega
          rw [hje, ← h1u]
          exact w1_mem_thetaVertList (by omega)
    · have hbc : e = (w1 (L1 + 1), w1 0) := mem_singleton_eq h
      rw [hbc]
      exact ⟨w1_mem_thetaVertList (by omega), w1_mem_thetaVertList (by omega)⟩

/-- Both endpoints of a used edge are visited. -/
theorem endpoints_visited_of_arcUsedUpTo (s : State) (N : Nat) {e : Point × Point}
    (h : arcUsedUpTo s N e) : visitedUpTo s N e.1 ∧ visitedUpTo s N e.2 := by
  obtain ⟨t, ht, hse⟩ := h
  rw [sameEdge_iff] at hse
  rcases hse with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have e1' : (run s t).pos = e.1 := e1
    have e2' : (run s (t + 1)).pos = e.2 := e2
    exact ⟨⟨t, by omega, e1'⟩, ⟨t + 1, by omega, e2'⟩⟩
  · have e1' : (run s (t + 1)).pos = e.1 := e2
    have e2' : (run s t).pos = e.2 := e1
    exact ⟨⟨t + 1, by omega, e1'⟩, ⟨t, by omega, e2'⟩⟩

theorem thetaVertList_visited (s : State) (N : Nat) {w1 w2 : Nat → Point} {L1 L2 : Nat}
    (hθE : ∀ e ∈ thetaEdgeList w1 w2 L1 L2, arcUsedUpTo s N e) :
    ∀ v ∈ thetaVertList w1 w2 L1 L2, visitedUpTo s N v := by
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have hiL : i < L1 + 2 := List.mem_range.mp hi
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · rw [hi0]
      exact (endpoints_visited_of_arcUsedUpTo s N (hθE _ chord_mem)).2
    · rcases Nat.lt_or_ge i (L1 + 1) with hilt | hige
      · obtain ⟨k, hk⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        have hmem := hθE _ (chain1Edge_mem (w1 := w1) (w2 := w2) (k := k) (by omega))
        have hthis : visitedUpTo s N (w1 (k + 1)) :=
          (endpoints_visited_of_arcUsedUpTo s N hmem).2
        rw [hk]
        exact hthis
      · have hie : i = L1 + 1 := by omega
        rw [hie]
        exact (endpoints_visited_of_arcUsedUpTo s N (hθE _ chord_mem)).1
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    have hkL : k < L2 := List.mem_range.mp hk
    have hmem := hθE _ (chain2Edge_mem (w1 := w1) (w2 := w2) (j := k) (by omega))
    exact (endpoints_visited_of_arcUsedUpTo s N hmem).2

/-! ## 6. Gate R1 for a theta core -/

/-- **Gate R1 (theta form).**  A theta core inside the finite-window used graph
already has cycle rank two; a re-entry into it (after an exit) forces cycle rank
at least three. -/
theorem rank_ge_three_of_theta_reentry (s : State) (N : Nat)
    {w1 w2 : Nat → Point} {L1 L2 : Nat}
    (h10 : w1 0 = w2 0) (h1u : w1 (L1 + 1) = w2 (L2 + 1))
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2)
    (hinj1 : ∀ i j, i ≤ L1 + 1 → j ≤ L1 + 1 → w1 i = w1 j → i = j)
    (hinj2 : ∀ i j, i ≤ L2 + 1 → j ≤ L2 + 1 → w2 i = w2 j → i = j)
    (hcross : ∀ i, i ≤ L1 + 1 → ∀ j, j ≤ L2 + 1 → w1 i = w2 j →
      (i = 0 ∧ j = 0) ∨ (i = L1 + 1 ∧ j = L2 + 1))
    (hdisj2 : ∀ j, j ≤ L2 + 1 → w2 j ≠ w1 1)
    (hθE : ∀ e ∈ thetaEdgeList w1 w2 L1 L2, arcUsedUpTo s N e)
    {tEx tRe : Nat} (hEx : tEx + 1 < N) (hRe : tRe + 1 ≤ N) (hlt : tEx < tRe)
    (hy' : Theta w1 w2 L1 L2 (run s tEx).pos)
    (hx : ¬ Theta w1 w2 L1 L2 (run s (tEx + 1)).pos)
    (hx' : ¬ Theta w1 w2 L1 L2 (run s tRe).pos)
    (hy : Theta w1 w2 L1 L2 (run s (tRe + 1)).pos)
    (hout : ∀ t, tEx < t → t ≤ tRe → ¬ Theta w1 w2 L1 L2 (run s t).pos) :
    3 ≤ rUsedUpTo s N := by
  have hmemIn : ∀ {x : Point}, Theta w1 w2 L1 L2 x → x ∈ thetaVertList w1 w2 L1 L2 :=
    fun {x} h => (mem_thetaVertList_iff (w1 := w1) (w2 := w2) h10 h1u (x := x)).mpr h
  have hmemOut : ∀ {x : Point}, x ∈ thetaVertList w1 w2 L1 L2 → Theta w1 w2 L1 L2 x :=
    fun {x} h => (mem_thetaVertList_iff (w1 := w1) (w2 := w2) h10 h1u (x := x)).mp h
  refine rank_ge_three_of_reentry (s := s) (N := N)
    (W0 := thetaVertList w1 w2 L1 L2) (E0 := thetaEdgeList w1 w2 L1 L2)
    (thetaVertList_nodup hinj1 hinj2 hcross)
    (thetaVertList_visited s N hθE)
    (thetaEdgeList_pairwise hinj1 hinj2 hcross hdisj2 hL1 hL2)
    hθE
    (thetaEdgeList_inW h10 h1u hL1)
    ?_ hEx hRe hlt ?_ ?_ ?_ ?_ ?_
  · rw [thetaVertList_length, thetaEdgeList_length]
    omega
  · exact hmemIn hy'
  · exact fun hq => hx (hmemOut hq)
  · exact fun hq => hx' (hmemOut hq)
  · exact hmemIn hy
  · exact fun t ht hle hq => hout t ht hle (hmemOut hq)

/-! ## 7. The one-way door from rank at most two -/

/-- **The dynamic one-way door follows from `rUsedUpTo <= 2`** (when the ant
starts inside the theta): a step from outside the theta back into it would be a
re-entry after an exit, which the gate forbids. -/
theorem honeway_of_rank_le_two (s : State) (N : Nat)
    {w1 w2 : Nat → Point} {L1 L2 : Nat}
    (h10 : w1 0 = w2 0) (h1u : w1 (L1 + 1) = w2 (L2 + 1))
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2)
    (hinj1 : ∀ i j, i ≤ L1 + 1 → j ≤ L1 + 1 → w1 i = w1 j → i = j)
    (hinj2 : ∀ i j, i ≤ L2 + 1 → j ≤ L2 + 1 → w2 i = w2 j → i = j)
    (hcross : ∀ i, i ≤ L1 + 1 → ∀ j, j ≤ L2 + 1 → w1 i = w2 j →
      (i = 0 ∧ j = 0) ∨ (i = L1 + 1 ∧ j = L2 + 1))
    (hdisj2 : ∀ j, j ≤ L2 + 1 → w2 j ≠ w1 1)
    (hθE : ∀ e ∈ thetaEdgeList w1 w2 L1 L2, arcUsedUpTo s N e)
    (hstart : Theta w1 w2 L1 L2 (run s 0).pos)
    (hrank : rUsedUpTo s N ≤ 2) :
    ∀ t, t < N → ¬ Theta w1 w2 L1 L2 (run s t).pos →
      Theta w1 w2 L1 L2 (run s (t + 1)).pos → False := by
  intro t htN hout' hin
  obtain ⟨tEx, htExle, htExθ, hmax⟩ :=
    exists_greatest_le (P := fun k => Theta w1 w2 L1 L2 (run s k).pos) t
      ⟨0, by omega, hstart⟩
  have htExt : tEx < t := by
    rcases Nat.lt_or_ge tEx t with h | h
    · exact h
    · have hte : tEx = t := by omega
      rw [hte] at htExθ
      exact absurd htExθ hout'
  have houtW : ∀ k, tEx < k → k ≤ t → ¬ Theta w1 w2 L1 L2 (run s k).pos := by
    intro k hk hkle hθ
    exact absurd (hmax k hkle hθ) (by omega)
  have h3 := rank_ge_three_of_theta_reentry (s := s) (N := N) h10 h1u hL1 hL2
    hinj1 hinj2 hcross hdisj2 hθE (tEx := tEx) (tRe := t) (by omega) (by omega)
    htExt htExθ (fun hq => houtW (tEx + 1) (by omega) (by omega) hq) hout' hin houtW
  omega

/-! ## 8. Composition with Round 68 -/

/-- **Unconditional theta bound from cycle rank at most two.**

Frame as in `Round68Theta.mult_le_three_of_theta_escape_bounded` (the theta
core is a subgraph of the used graph, theta cells only have theta edges or
escapes), plus: the ant starts inside the theta.  Then

    `rUsedUpTo s N <= 2  ==>  mult s N (u,v) <= 3`,

with **no one-way-door hypothesis**: the door is derived from the rank bound by
the gate R1. -/
theorem mult_le_three_of_rank_le_two (s : State) (N : Nat) {u v : Point}
    {w1 w2 : Nat → Point} {L1 L2 : Nat}
    (h10 : w1 0 = v) (h1u : w1 (L1 + 1) = u)
    (h20 : w2 0 = v) (h2u : w2 (L2 + 1) = u)
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2)
    (hinj1 : ∀ i j, i ≤ L1 + 1 → j ≤ L1 + 1 → w1 i = w1 j → i = j)
    (hinj2 : ∀ i j, i ≤ L2 + 1 → j ≤ L2 + 1 → w2 i = w2 j → i = j)
    (hdisj2 : ∀ j, j ≤ L2 + 1 → w2 j ≠ w1 1)
    (hdisj1 : ∀ j, j ≤ L1 + 1 → w1 j ≠ w2 1)
    (hdeg_u : ∀ q, usedEdge s u q →
      q = v ∨ q = w1 L1 ∨ q = w2 L2 ∨ ¬ Theta w1 w2 L1 L2 q)
    (hdeg_v : ∀ q, usedEdge s v q →
      q = u ∨ q = w1 1 ∨ q = w2 1 ∨ ¬ Theta w1 w2 L1 L2 q)
    (hchain1 : ∀ j, 1 ≤ j → j ≤ L1 → ∀ q, usedEdge s (w1 j) q →
      q = w1 (j - 1) ∨ q = w1 (j + 1) ∨ ¬ Theta w1 w2 L1 L2 q)
    (hchain2 : ∀ j, 1 ≤ j → j ≤ L2 → ∀ q, usedEdge s (w2 j) q →
      q = w2 (j - 1) ∨ q = w2 (j + 1) ∨ ¬ Theta w1 w2 L1 L2 q)
    (hcross : ∀ i, i ≤ L1 + 1 → ∀ j, j ≤ L2 + 1 → w1 i = w2 j →
      (i = 0 ∧ j = 0) ∨ (i = L1 + 1 ∧ j = L2 + 1))
    (hθE : ∀ e ∈ thetaEdgeList w1 w2 L1 L2, arcUsedUpTo s N e)
    (hstart : Theta w1 w2 L1 L2 (run s 0).pos)
    (hrank : rUsedUpTo s N ≤ 2) :
    mult s N (u, v) ≤ 3 :=
  mult_le_three_of_theta_escape_bounded s N h10 h1u h20 h2u hL1 hL2 hinj1 hinj2
    hdisj2 hdisj1 hdeg_u hdeg_v hchain1 hchain2
    (honeway_of_rank_le_two s N (h10.trans h20.symm) (h1u.trans h2u.symm) hL1 hL2
      hinj1 hinj2 hcross hdisj2 hθE hstart hrank)

/-- The `Int`-valued form of the cycle-rank hypothesis. -/
theorem mult_le_three_of_rankZ_le_two (s : State) (N : Nat) {u v : Point}
    {w1 w2 : Nat → Point} {L1 L2 : Nat}
    (h10 : w1 0 = v) (h1u : w1 (L1 + 1) = u)
    (h20 : w2 0 = v) (h2u : w2 (L2 + 1) = u)
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2)
    (hinj1 : ∀ i j, i ≤ L1 + 1 → j ≤ L1 + 1 → w1 i = w1 j → i = j)
    (hinj2 : ∀ i j, i ≤ L2 + 1 → j ≤ L2 + 1 → w2 i = w2 j → i = j)
    (hdisj2 : ∀ j, j ≤ L2 + 1 → w2 j ≠ w1 1)
    (hdisj1 : ∀ j, j ≤ L1 + 1 → w1 j ≠ w2 1)
    (hdeg_u : ∀ q, usedEdge s u q →
      q = v ∨ q = w1 L1 ∨ q = w2 L2 ∨ ¬ Theta w1 w2 L1 L2 q)
    (hdeg_v : ∀ q, usedEdge s v q →
      q = u ∨ q = w1 1 ∨ q = w2 1 ∨ ¬ Theta w1 w2 L1 L2 q)
    (hchain1 : ∀ j, 1 ≤ j → j ≤ L1 → ∀ q, usedEdge s (w1 j) q →
      q = w1 (j - 1) ∨ q = w1 (j + 1) ∨ ¬ Theta w1 w2 L1 L2 q)
    (hchain2 : ∀ j, 1 ≤ j → j ≤ L2 → ∀ q, usedEdge s (w2 j) q →
      q = w2 (j - 1) ∨ q = w2 (j + 1) ∨ ¬ Theta w1 w2 L1 L2 q)
    (hcross : ∀ i, i ≤ L1 + 1 → ∀ j, j ≤ L2 + 1 → w1 i = w2 j →
      (i = 0 ∧ j = 0) ∨ (i = L1 + 1 ∧ j = L2 + 1))
    (hθE : ∀ e ∈ thetaEdgeList w1 w2 L1 L2, arcUsedUpTo s N e)
    (hstart : Theta w1 w2 L1 L2 (run s 0).pos)
    (hrank : rUsedUpToZ s N ≤ 2) :
    mult s N (u, v) ≤ 3 := by
  refine mult_le_three_of_rank_le_two s N h10 h1u h20 h2u hL1 hL2 hinj1 hinj2
    hdisj2 hdisj1 hdeg_u hdeg_v hchain1 hchain2 hcross hθE hstart ?_
  rw [rUsedUpTo_eq_qUsed, rUsedUpToZ_eq_qUsed] at *
  omega

end LangtonsAnt.Round69
