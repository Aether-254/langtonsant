import Round154RankOneCorridor

namespace LangtonsAnt.Round155
open Round69 Round154

/-- A repeated landing is either the first traversal of a non-tree edge or a
later traversal of an old edge. Here positions include the initial vertex. -/
theorem vertexRevisits_eq_rank_add_edgeRevisits (s : State) (n : Nat) :
    n + 1 - VupTo s n = rUsedUpTo s n + (n - EupTo s n) := by
  have hv := VupTo_le_EupTo_succ s n
  have he : EupTo s n ≤ n := by
    rw [EupTo_eq]
    simpa only [List.length_range] using
      (List.countP_le_length (p := firstEdgeAt s) (l := List.range n))
  unfold rUsedUpTo
  omega

/-- In a prefix of cycle rank at most one, at most two landings are repeats. -/
theorem rankOne_vertexRevisits_le_two (s : State) (n : Nat)
    (h : rUsedUpTo s n ≤ 1) : n + 1 - VupTo s n ≤ 2 := by
  rw [vertexRevisits_eq_rank_add_edgeRevisits]
  have := r154_global_corridor s n h
  omega

theorem rankOne_vertexRevisit_bound_sharp :
    ∃ s : State, rUsedUpTo s 10 ≤ 1 ∧ 10 + 1 - VupTo s 10 = 2 := by
  have hh := r154_sharp_witness
  refine ⟨sharpBoard, by omega, ?_⟩
  rw [vertexRevisits_eq_rank_add_edgeRevisits]
  omega

#print axioms vertexRevisits_eq_rank_add_edgeRevisits
#print axioms rankOne_vertexRevisits_le_two
#print axioms rankOne_vertexRevisit_bound_sharp
end LangtonsAnt.Round155
