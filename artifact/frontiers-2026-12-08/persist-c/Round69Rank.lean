/-
  Round69Rank.lean -- Round 69 (track C): finite-window cycle rank, gate R1, and
  the unconditional theta bound from rank at most two.

  ## Results (all pure Lean 4 kernel, no Mathlib, no `sorry`, no `native_decide`)

  ### (A) The finite-window used graph and its cycle rank  (`r69_rank_defs`)

    `vertsUpTo s N`  deduplicated visited cells of the window `[0,N]`,
    `edgesUpTo s N`  deduplicated used undirected edges of the window `[0,N)`,
    `rUsedUpTo s N = (edgesUpTo s N).length + 1 - (vertsUpTo s N).length`
    `rUsedUpToZ s N = (E : Int) - (V : Int) + 1`.

  Key identity (`rUsedUpTo_eq_qUsed`): the cycle rank equals the number of
  "non-tree" steps of the trajectory walk,

    `rUsedUpTo s N = qUsed s N`  where
    `qUsed s N = #{ t < N : arcAt s t is the first traversal of its undirected
                              edge and its landing cell is not new }`.

  ### (B) The spanning-tree bound  (`r69_rank_forest`)

    `forest_bound`: tree edges with both endpoints in a deduplicated vertex list
    `W` number at most `|W| - 1` (first-visit times strictly increase along a
    tree edge; the child map misses the `fv`-minimal element of `W`).

  ### (C) Gate R1  (`r69_rank_gate`)

    `rank_ge_three_of_reentry`: a deduplicated subgraph `(W0,E0)` with cycle rank
    at least two (`|E0| >= |W0| + 1`), an exit from `W0` at time `tEx`, an
    excursion outside `W0` and a re-entry at `tRe + 1` force

        `3 <= rUsedUpTo s N`.

    The excursion is an ear: `E_seg >= k - 1` by walk connectivity, so the
    enlarged subgraph has surplus `>= 2`, hence at least three non-tree edges.

  ### (D) Theta instantiation  (`r69_rank_theta`)

    `thetaVertList` (`L1 + L2 + 2` cells), `thetaEdgeList` (`L1 + L2 + 3`
    edges: two chains plus the chord), deduplicated under the hypothesis

      `hcross : w1 i = w2 j -> (i = 0 ∧ j = 0) ∨ (i = L1+1 ∧ j = L2+1)`
      (the chains meet only in the two endpoints `v` and `u`),

    `rank_ge_three_of_theta_reentry`: gate R1 in theta form,
    `honeway_of_rank_le_two`: `rUsedUpTo s N <= 2` (and the ant starts in the
    theta) implies the dynamic one-way door,
    `mult_le_three_of_rank_le_two` / `mult_le_three_of_rankZ_le_two`: the
    composition with `Round68Theta.mult_le_three_of_theta_escape_bounded`.

  ## Residual hypotheses of the composed theorem

    * the Round-68 theta frame: each theta cell's used edges are theta edges or
      leave the theta (`hdeg_u`, `hdeg_v`, `hchain1`, `hchain2`), including the
      chain-injectivity and neighbour-disjointness hypotheses;
    * `hcross`  the two chains meet only in `u` and `v` (a genuine theta core);
    * `hθE`     every theta edge is used within the window `[0,N)`;
    * `hstart`  the ant is inside the theta at time `0`.

  What is *not* claimed: the highway conjecture, or that `rUsedUpTo <= 2`
  holds for general trajectories.  Gate R1 is about the implication
  "theta core + re-entry => rank >= 3" only.
-/
import r69_rank_theta

namespace LangtonsAnt.Round69

open LangtonsAnt
open LangtonsAnt.Round62
open LangtonsAnt.Round63
open LangtonsAnt.Round64
open LangtonsAnt.Round67
open LangtonsAnt.Round68
open Classical

/-! ## Summary of the exported interface -/

/-- Cycle rank of the finite-window used graph (deduplicated vertex/edge lists). -/
theorem summary_rank_def (s : State) (N : Nat) :
    rUsedUpTo s N = (edgesUpTo s N).length + 1 - (vertsUpTo s N).length := rfl

/-- The cycle rank equals the number of non-tree steps. -/
theorem summary_rank_eq_qUsed (s : State) (N : Nat) :
    rUsedUpTo s N = qUsed s N := rUsedUpTo_eq_qUsed s N

/-- The `Int` version of the rank identity. -/
theorem summary_rankZ_eq_qUsed (s : State) (N : Nat) :
    rUsedUpToZ s N = (qUsed s N : Int) := rUsedUpToZ_eq_qUsed s N

/-- Rank zero-or-more: the used graph of a walk has at least `V - 1` edges. -/
theorem summary_rank_nonneg (s : State) (N : Nat) : VupTo s N ≤ EupTo s N + 1 :=
  VupTo_le_EupTo_succ s N

/-- The number of distinct used edges is the number of first traversals. -/
theorem summary_edges_eq (s : State) (N : Nat) :
    EupTo s N = (List.range N).countP (firstEdgeAt s) := EupTo_eq s N

/-- The number of distinct visited cells is one more than the number of fresh
landings. -/
theorem summary_verts_eq (s : State) (N : Nat) : VupTo s N = landCount s N + 1 :=
  VupTo_eq_landCount_add_one s N

/-
  The gate, the door and the composed bound are exported directly:

  * `rank_ge_three_of_reentry`      -- gate R1, abstract graph form
  * `rank_ge_three_of_theta_reentry`-- gate R1, theta form
  * `honeway_of_rank_le_two`        -- dynamic one-way door from rank <= 2
  * `mult_le_three_of_rank_le_two`  -- composed: rank <= 2 ==> mult (u,v) <= 3
  * `mult_le_three_of_rankZ_le_two` -- same, with the `Int` cycle rank
-/

end LangtonsAnt.Round69

/-! ## Axiom audit -/

#print axioms LangtonsAnt.Round69.rUsedUpTo_eq_qUsed
#print axioms LangtonsAnt.Round69.rUsedUpToZ_eq_qUsed
#print axioms LangtonsAnt.Round69.VupTo_le_EupTo_succ
#print axioms LangtonsAnt.Round69.forest_bound
#print axioms LangtonsAnt.Round69.exists_least_of_exists
#print axioms LangtonsAnt.Round69.exists_greatest_le
#print axioms LangtonsAnt.Round69.minElemAux_spec
#print axioms LangtonsAnt.Round69.firstArc_spec
#print axioms LangtonsAnt.Round69.rank_ge_three_of_reentry
#print axioms LangtonsAnt.Round69.rank_ge_three_of_theta_reentry
#print axioms LangtonsAnt.Round69.honeway_of_rank_le_two
#print axioms LangtonsAnt.Round69.mult_le_three_of_rank_le_two
#print axioms LangtonsAnt.Round69.mult_le_three_of_rankZ_le_two
#print axioms LangtonsAnt.Round69.thetaVertList_nodup
#print axioms LangtonsAnt.Round69.thetaEdgeList_pairwise
#print axioms LangtonsAnt.Round69.mem_thetaVertList_iff
