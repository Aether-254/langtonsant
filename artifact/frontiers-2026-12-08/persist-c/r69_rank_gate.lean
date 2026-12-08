/-
  r69_rank_gate.lean -- Round 69 (track C), part 3: the graph-theoretic gate R1.

  Let `(W0, E0)` be a deduplicated subgraph of the finite-window used graph with
  `|E0| >= |W0| + 1`, i.e. cycle rank at least two (a theta core: two vertices
  joined by three internally disjoint paths).  If the ant exits `W0` at time
  `tEx`, stays outside `W0` up to time `tRe` and re-enters at `tRe + 1`, then
  the used graph of the window has cycle rank at least three:

      `3 <= rUsedUpTo s N`.

  The excursion is an *ear*: if `k` is the number of distinct cells of the
  excursion and `E_seg` the number of distinct edges it uses, walk connectivity
  gives `E_seg >= k - 1`.  So the subgraph
  `W = W0 ++ excursion`, `E = E0 ++ {exit} ++ segment ++ {re-entry}` satisfies
  `|E| = |E0| + E_seg + 2 >= |W0| + k + 2 = |W| + 2`.  At most `|W| - 1` used
  edges with both endpoints in `W` are tree edges (`forest_bound`), so at least
  three are non-tree edges; these inject into the `qUsed` steps, and
  `rUsedUpTo = qUsed`.

  Pure Lean 4 core; no Mathlib, no `sorry`, no `native_decide`.
-/
import r69_rank_forest

namespace LangtonsAnt.Round69

open LangtonsAnt
open LangtonsAnt.Round62
open LangtonsAnt.Round63
open LangtonsAnt.Round67
open LangtonsAnt.Round64
open LangtonsAnt.Round68
open Classical

/-! ## 1. Used arcs, tree edges, first occurrences -/

/-- The undirected edge of `e` is used by some step below `N`. -/
def arcUsedUpTo (s : State) (N : Nat) (e : Point × Point) : Prop :=
  ∃ t, t < N ∧ SameEdge (arcAt s t) e

theorem arcUsedUpTo_iff_usedEdgeUpTo (s : State) (N : Nat) (x y : Point) :
    arcUsedUpTo s N (x, y) ↔ usedEdgeUpTo s N x y := by
  unfold arcUsedUpTo usedEdgeUpTo
  constructor
  · intro ⟨t, ht, h⟩
    rw [sameEdge_iff] at h
    rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨t, ht, by rw [Prod.ext_iff]; exact ⟨e1, e2⟩⟩
    · exact Or.inr ⟨t, ht, by rw [Prod.ext_iff]; exact ⟨e1, e2⟩⟩
  · intro h
    rcases h with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
    · refine ⟨t, ht, ?_⟩
      rw [sameEdge_iff, h]
      exact Or.inl ⟨rfl, rfl⟩
    · refine ⟨t, ht, ?_⟩
      rw [sameEdge_iff, h]
      exact Or.inr ⟨rfl, rfl⟩

theorem arcUsedUpTo_of_step (s : State) (N : Nat) {t : Nat} (ht : t < N) :
    arcUsedUpTo s N (arcAt s t) :=
  ⟨t, ht, sameEdge_refl _⟩

/-- The undirected edge of `e` is traversed at some step below `N` as a fresh
landing, i.e. it is a first-visit ("tree") edge. -/
def isTreeEdge (s : State) (N : Nat) (e : Point × Point) : Bool :=
  (List.range N).any (fun t => freshLand s t && decide (SameEdge (arcAt s t) e))

theorem isTreeEdge_spec (s : State) (N : Nat) {e : Point × Point}
    (h : isTreeEdge s N e = true) :
    ∃ t, t < N ∧ freshLand s t = true ∧ SameEdge (arcAt s t) e := by
  obtain ⟨t, ht, hany⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true] at hany
  exact ⟨t, List.mem_range.mp ht, hany.1, of_decide_eq_true hany.2⟩

/-- Witness for `isTreeEdge`. -/
noncomputable def treeWit (s : State) (N : Nat) (e : Point × Point) : Nat :=
  if h : ∃ t, t < N ∧ freshLand s t = true ∧ SameEdge (arcAt s t) e then
    Classical.choose h
  else 0

theorem treeWit_spec (s : State) (N : Nat) {e : Point × Point}
    (h : ∃ t, t < N ∧ freshLand s t = true ∧ SameEdge (arcAt s t) e) :
    treeWit s N e < N ∧ freshLand s (treeWit s N e) = true ∧
      SameEdge (arcAt s (treeWit s N e)) e := by
  unfold treeWit
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- Least step traversing a given undirected edge. -/
noncomputable def firstArc (s : State) (N : Nat) (e : Point × Point) : Nat :=
  if h : arcUsedUpTo s N e then Classical.choose (exists_least_of_exists h) else 0

theorem firstArc_spec (s : State) (N : Nat) {e : Point × Point} (h : arcUsedUpTo s N e) :
    firstArc s N e < N ∧ SameEdge (arcAt s (firstArc s N e)) e ∧
      ∀ u < firstArc s N e, ¬ SameEdge (arcAt s u) (arcAt s (firstArc s N e)) := by
  unfold firstArc
  rw [dite_eq_left h]
  have hspec := Classical.choose_spec (exists_least_of_exists h)
  refine ⟨hspec.1.1, hspec.1.2, ?_⟩
  intro u hu hse
  exact hspec.2 u hu ⟨by omega, sameEdge_trans hse hspec.1.2⟩

theorem firstEdgeAt_firstArc (s : State) (N : Nat) {e : Point × Point}
    (h : arcUsedUpTo s N e) : firstEdgeAt s (firstArc s N e) = true := by
  rw [firstEdgeAt_iff]
  exact (firstArc_spec s N h).2.2

theorem not_freshLand_firstArc (s : State) (N : Nat) {e : Point × Point}
    (h : arcUsedUpTo s N e) (hnt : isTreeEdge s N e = false) :
    freshLand s (firstArc s N e) = false := by
  cases hb : freshLand s (firstArc s N e) with
  | false => rfl
  | true =>
    exfalso
    have his : isTreeEdge s N e = true := by
      unfold isTreeEdge
      rw [List.any_eq_true]
      refine ⟨firstArc s N e, List.mem_range.mpr (by have := (firstArc_spec s N h).1; omega), ?_⟩
      rw [Bool.and_eq_true]
      exact ⟨hb, decide_eq_true (firstArc_spec s N h).2.1⟩
    rw [hnt] at his
    exact absurd his (by simp)

theorem firstArc_le_of_sameEdge (s : State) (N : Nat) {e f : Point × Point}
    (he : arcUsedUpTo s N e) (hf : arcUsedUpTo s N f) (hse : SameEdge e f) :
    firstArc s N e = firstArc s N f := by
  have key : ∀ a b, arcUsedUpTo s N a → arcUsedUpTo s N b → SameEdge a b →
      firstArc s N a ≤ firstArc s N b := by
    intro a b ha hb hab
    have hs := firstArc_spec s N ha
    have ht := firstArc_spec s N hb
    refine Nat.le_of_not_lt (fun hlt => ?_)
    refine hs.2.2 (firstArc s N b) hlt ?_
    exact sameEdge_trans (sameEdge_trans ht.2.1 (sameEdge_symm hab)) (sameEdge_symm hs.2.1)
  exact Nat.le_antisymm (key _ _ he hf hse) (key _ _ hf he (sameEdge_symm hse))

/-! ## 2. List length splitting -/

theorem length_filter_add_filter {α : Type} (l : List α) (p : α → Bool) :
    l.length = (l.filter p).length + (l.filter (fun a => !p a)).length := by
  have hft : (l.filter (fun _ => true)) = l := List.filter_eq_self.mpr (fun a _ => rfl)
  have h := countP_split l (fun _ => true) p
  simp only [Bool.true_and, List.countP_eq_length_filter, hft] at h
  exact h

theorem nodup_map_of_injOn {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (h : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.map_cons, List.nodup_cons]
    have hxt : x ∉ t := (List.nodup_cons.mp hnd).1
    have hnd' : t.Nodup := (List.nodup_cons.mp hnd).2
    refine ⟨?_, ih hnd' ?_⟩
    · intro hmem
      obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
      have hxy : x = y := h x List.mem_cons_self y (List.mem_cons_of_mem x hy) heq.symm
      exact hxt (hxy ▸ hy)
    · intro a ha b hb
      exact h a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)

theorem not_sameEdge_of_pairwise_mem {l : List (Point × Point)}
    (hnd : l.Pairwise (fun a b => ¬ SameEdge a b)) {e f : Point × Point}
    (he : e ∈ l) (hf : f ∈ l) (hne : e ≠ f) : ¬ SameEdge e f := by
  induction l with
  | nil => exact absurd he List.not_mem_nil
  | cons x t ih =>
    rw [List.pairwise_cons] at hnd
    rcases List.mem_cons.mp he with he0 | he'
    · rcases List.mem_cons.mp hf with hf0 | hf'
      · exact fun _ => hne (he0.trans hf0.symm)
      · exact fun hse => hnd.1 f hf' (he0 ▸ hse)
    · rcases List.mem_cons.mp hf with hf0 | hf'
      · exact fun hse => hnd.1 e he' (hf0 ▸ sameEdge_symm hse)
      · exact ih hnd.2 he' hf'

theorem nodup_of_pairwise_not_sameEdge {l : List (Point × Point)}
    (hnd : l.Pairwise (fun a b => ¬ SameEdge a b)) : l.Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  exact List.Pairwise.imp (fun {a b} hse (heq : a = b) => hse (Or.inl heq)) hnd

theorem not_sameEdge_of_out {e f : Point × Point} {W : List Point}
    (he : e.1 ∈ W ∨ e.2 ∈ W) (hf : f.1 ∉ W ∧ f.2 ∉ W) : ¬ SameEdge e f := by
  intro hse
  rw [sameEdge_iff] at hse
  rcases hse with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases he with h | h
    · exact hf.1 (h1 ▸ h)
    · exact hf.2 (h2 ▸ h)
  · rcases he with h | h
    · exact hf.2 (h1 ▸ h)
    · exact hf.1 (h2 ▸ h)

theorem mem_singleton_eq {α : Type} {x a : α} (h : x ∈ [a]) : x = a := by
  rcases List.mem_cons.mp h with h' | h'
  · exact h'
  · exact absurd h' List.not_mem_nil

theorem pairwise_append_of {α : Type} {R : α → α → Prop} {A B : List α}
    (hA : A.Pairwise R) (hB : B.Pairwise R) (hAB : ∀ a ∈ A, ∀ b ∈ B, R a b) :
    (A ++ B).Pairwise R := by
  rw [List.pairwise_append]
  exact ⟨hA, hB, fun a ha b hb => hAB a ha b hb⟩

theorem endpoints_mem_of_sameEdge {a b : Point × Point} {W : List Point}
    (hse : SameEdge a b) (hb : b.1 ∈ W ∧ b.2 ∈ W) : a.1 ∈ W ∧ a.2 ∈ W := by
  rw [sameEdge_iff] at hse
  rcases hse with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨e1 ▸ hb.1, e2 ▸ hb.2⟩
  · exact ⟨e1 ▸ hb.2, e2 ▸ hb.1⟩

theorem not_sameEdge_of_oneOut_bothIn {A B : Point × Point} {W : List Point}
    (hA : A.1 ∉ W ∨ A.2 ∉ W) (hB : B.1 ∈ W ∧ B.2 ∈ W) : ¬ SameEdge A B := by
  intro hse
  rw [sameEdge_iff] at hse
  rcases hse with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases hA with h | h
    · exact h (h1 ▸ hB.1)
    · exact h (h2 ▸ hB.2)
  · rcases hA with h | h
    · exact h (h1 ▸ hB.2)
    · exact h (h2 ▸ hB.1)

/-- Every visited cell appears in the deduplicated vertex list. -/
theorem mem_vertsUpTo_of_visited (s : State) (N : Nat) {v : Point}
    (h : visitedUpTo s N v) : v ∈ vertsUpTo s N := by
  have hv : (run s (fv s N v)).pos = v := fv_visit s N h
  unfold vertsUpTo
  refine List.mem_map.mpr ⟨fv s N v, List.mem_filter.mpr ⟨List.mem_range.mpr (by
    have := fv_le s N h; omega), ?_⟩, hv⟩
  unfold firstVisitAt
  rw [List.all_eq_true]
  intro u hu
  refine decide_eq_true ?_
  rw [hv]
  exact (fv_spec s N h).2.2 u (List.mem_range.mp hu)

theorem pos_run_add (s : State) (m n : Nat) :
    (run (run s m) n).pos = (run s (m + n)).pos := by
  rw [run_add]

theorem arcAt_run_add (s : State) (σ u : Nat) :
    arcAt s (σ + u) = arcAt (run s σ) u := by
  unfold arcAt
  have h1 : (run s (σ + u)).pos = (run (run s σ) u).pos := by rw [run_add]
  have h2 : (run s (σ + u + 1)).pos = (run (run s σ) (u + 1)).pos := by
    rw [show σ + u + 1 = σ + (u + 1) from rfl, run_add]
  rw [h1, h2]

/-- The steps counted by `qUsed`, as a list. -/
def qList (s : State) (N : Nat) : List Nat :=
  (List.range N).filter (fun t => firstEdgeAt s t && !freshLand s t)

theorem qUsed_eq_qList (s : State) (N : Nat) : qUsed s N = (qList s N).length := by
  unfold qUsed qList
  rw [List.countP_eq_length_filter]

/-- **Gate R1.**  If the finite-window used graph contains a deduplicated
subgraph `(W0, E0)` of cycle rank at least two (`|E0| >= |W0| + 1`), and the ant
leaves `W0` at time `tEx`, stays outside `W0` until time `tRe` and re-enters at
`tRe + 1`, then the used graph of the window has cycle rank at least three. -/
theorem rank_ge_three_of_reentry (s : State) (N : Nat)
    {W0 : List Point} (hW0 : W0.Nodup)
    (hvis0 : ∀ v ∈ W0, visitedUpTo s N v)
    {E0 : List (Point × Point)} (hE0nd : E0.Pairwise (fun a b => ¬ SameEdge a b))
    (hE0used : ∀ e ∈ E0, arcUsedUpTo s N e)
    (hE0inW : ∀ e ∈ E0, e.1 ∈ W0 ∧ e.2 ∈ W0)
    (hsurplus : W0.length + 1 ≤ E0.length)
    {tEx tRe : Nat} (hEx : tEx + 1 < N) (hRe : tRe + 1 ≤ N) (hlt : tEx < tRe)
    (hy'W0 : (run s tEx).pos ∈ W0)
    (hxW0 : (run s (tEx + 1)).pos ∉ W0)
    (hx'W0 : (run s tRe).pos ∉ W0)
    (hyW0 : (run s (tRe + 1)).pos ∈ W0)
    (hout : ∀ t, tEx < t → t ≤ tRe → (run s t).pos ∉ W0) :
    3 ≤ rUsedUpTo s N := by
  let Vseg := vertsUpTo (run s (tEx + 1)) (tRe - (tEx + 1))
  let Eseg := edgesUpTo (run s (tEx + 1)) (tRe - (tEx + 1))
  let W := W0 ++ Vseg
  let Eall := E0 ++ (arcAt s tEx :: (Eseg ++ [arcAt s tRe]))
  have hsegOut : ∀ u, u ≤ tRe - (tEx + 1) → (run s (tEx + 1 + u)).pos ∉ W0 := by
    intro u hu
    exact hout (tEx + 1 + u) (by omega) (by omega)
  have hVsegMem : ∀ v ∈ Vseg, visitedUpTo (run s (tEx + 1)) (tRe - (tEx + 1)) v :=
    fun v hv => mem_vertsUpTo _ _ _ hv
  have hVsegOut : ∀ v ∈ Vseg, v ∉ W0 := by
    intro v hv hvin
    obtain ⟨k, hk, hkpos⟩ := hVsegMem v hv
    have h1 : (run s (tEx + 1 + k)).pos = v := by
      rw [run_add]
      exact hkpos
    exact hsegOut k hk (by rw [h1]; exact hvin)
  have hVsegVisited : ∀ v ∈ Vseg, visitedUpTo s N v := by
    intro v hv
    obtain ⟨k, hk, hkpos⟩ := hVsegMem v hv
    exact ⟨tEx + 1 + k, by omega, by rw [run_add]; exact hkpos⟩
  have hWnd : W.Nodup := by
    show (W0 ++ Vseg).Nodup
    rw [List.nodup_append]
    exact ⟨hW0, vertsUpTo_nodup _ _, fun a ha b hb heq => hVsegOut b hb (heq ▸ ha)⟩
  have hWvis : ∀ v ∈ W, visitedUpTo s N v := by
    intro v hv
    have hv' : v ∈ W0 ++ Vseg := hv
    rcases List.mem_append.mp hv' with h | h
    · exact hvis0 v h
    · exact hVsegVisited v h
  have hEsegUsed : ∀ e ∈ Eseg, arcUsedUpTo s N e := by
    intro e he
    obtain ⟨u, hu, -, heq⟩ := mem_edgesUpTo (run s (tEx + 1)) (tRe - (tEx + 1)) e he
    have harc : arcAt s (tEx + 1 + u) = e := by
      rw [arcAt_run_add]
      exact heq
    refine ⟨tEx + 1 + u, by omega, ?_⟩
    rw [harc]
    exact sameEdge_refl e
  have hEsegOut : ∀ e ∈ Eseg, e.1 ∉ W0 ∧ e.2 ∉ W0 := by
    intro e he
    obtain ⟨u, hu, -, heq⟩ := mem_edgesUpTo (run s (tEx + 1)) (tRe - (tEx + 1)) e he
    have harc : arcAt s (tEx + 1 + u) = e := by
      rw [arcAt_run_add]
      exact heq
    have h1 : (run s (tEx + 1 + u)).pos ∉ W0 := hsegOut u (by omega)
    have h2 : (run s (tEx + 1 + u + 1)).pos ∉ W0 := by
      have := hsegOut (u + 1) (by omega)
      rwa [show tEx + 1 + (u + 1) = tEx + 1 + u + 1 from rfl] at this
    have he1 : e.1 = (run s (tEx + 1 + u)).pos := by rw [← harc]; rfl
    have he2 : e.2 = (run s (tEx + 1 + u + 1)).pos := by rw [← harc]; rfl
    rw [he1, he2]
    exact ⟨h1, h2⟩
  have hEsegInW : ∀ e ∈ Eseg, e.1 ∈ W ∧ e.2 ∈ W := by
    intro e he
    obtain ⟨u, hu, -, heq⟩ := mem_edgesUpTo (run s (tEx + 1)) (tRe - (tEx + 1)) e he
    have harc : arcAt s (tEx + 1 + u) = e := by
      rw [arcAt_run_add]
      exact heq
    have h1 : e.1 = (run s (tEx + 1 + u)).pos := by rw [← harc]; rfl
    have h2 : e.2 = (run s (tEx + 1 + u + 1)).pos := by rw [← harc]; rfl
    refine ⟨?_, ?_⟩
    · rw [h1]
      exact List.mem_append.mpr (Or.inr (mem_vertsUpTo_of_visited _ _
        ⟨u, by omega, pos_run_add s (tEx + 1) u⟩))
    · rw [h2]
      exact List.mem_append.mpr (Or.inr (mem_vertsUpTo_of_visited _ _
        ⟨u + 1, by omega, pos_run_add s (tEx + 1) (u + 1)⟩))
  have hEsegNd : Eseg.Pairwise (fun a b => ¬ SameEdge a b) :=
    edgesUpTo_pairwise _ _
  -- the exit and re-entry edges
  have hexitInW : (arcAt s tEx).1 ∈ W ∧ (arcAt s tEx).2 ∈ W := by
    refine ⟨?_, ?_⟩
    · show (run s tEx).pos ∈ W0 ++ Vseg
      exact List.mem_append.mpr (Or.inl hy'W0)
    · show (run s (tEx + 1)).pos ∈ W0 ++ Vseg
      exact List.mem_append.mpr (Or.inr (mem_vertsUpTo_of_visited _ _
        ⟨0, by omega, rfl⟩))
  have hreInW : (arcAt s tRe).1 ∈ W ∧ (arcAt s tRe).2 ∈ W := by
    refine ⟨?_, ?_⟩
    · show (run s tRe).pos ∈ W0 ++ Vseg
      exact List.mem_append.mpr (Or.inr (mem_vertsUpTo_of_visited _ _
        ⟨tRe - (tEx + 1), by omega, by
          show (run (run s (tEx + 1)) (tRe - (tEx + 1))).pos = (run s tRe).pos
          rw [pos_run_add, show (tEx + 1) + (tRe - (tEx + 1)) = tRe from by omega]⟩))
    · show (run s (tRe + 1)).pos ∈ W0 ++ Vseg
      exact List.mem_append.mpr (Or.inl hyW0)
  -- pairwise distinctness of all used edges in `Eall`
  have hexitOut : (arcAt s tEx).1 ∉ W0 ∨ (arcAt s tEx).2 ∉ W0 := Or.inr hxW0
  have hreOut : (arcAt s tRe).1 ∉ W0 ∨ (arcAt s tRe).2 ∉ W0 := Or.inl hx'W0
  have hexitVsE0 : ∀ e ∈ E0, ¬ SameEdge (arcAt s tEx) e :=
    fun e he => not_sameEdge_of_oneOut_bothIn hexitOut (hE0inW e he)
  have hreVsE0 : ∀ e ∈ E0, ¬ SameEdge (arcAt s tRe) e :=
    fun e he => not_sameEdge_of_oneOut_bothIn hreOut (hE0inW e he)
  have hexitVsEseg : ∀ e ∈ Eseg, ¬ SameEdge (arcAt s tEx) e :=
    fun e he => not_sameEdge_of_out (Or.inl hy'W0) (hEsegOut e he)
  have hreVsEseg : ∀ e ∈ Eseg, ¬ SameEdge (arcAt s tRe) e :=
    fun e he => not_sameEdge_of_out (Or.inr hyW0) (hEsegOut e he)
  have hexitVsRe : ¬ SameEdge (arcAt s tEx) (arcAt s tRe) := by
    intro hse
    rw [sameEdge_iff] at hse
    have hex : arcAt s tEx = ((run s tEx).pos, (run s (tEx + 1)).pos) := rfl
    have hre : arcAt s tRe = ((run s tRe).pos, (run s (tRe + 1)).pos) := rfl
    rw [hex, hre] at hse
    rcases hse with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have h : (run s tEx).pos = (run s tRe).pos := e1
      exact hx'W0 (by rw [← h]; exact hy'W0)
    · have hy'y : (run s tEx).pos = (run s (tRe + 1)).pos := e1
      have hxx' : (run s (tEx + 1)).pos = (run s tRe).pos := e2
      refine no_reverse_arc s (t1 := tEx) hex ⟨tRe, ?_⟩
      rw [hre, ← hxx', ← hy'y]
  have hEallNd : Eall.Pairwise (fun a b => ¬ SameEdge a b) := by
    show (E0 ++ (arcAt s tEx :: (Eseg ++ [arcAt s tRe]))).Pairwise (fun a b => ¬ SameEdge a b)
    refine pairwise_append_of hE0nd ?_ ?_
    · rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro b hb
        rcases List.mem_append.mp hb with h | h
        · exact hexitVsEseg b h
        · have hba : b = arcAt s tRe := mem_singleton_eq h
          rw [hba]
          exact hexitVsRe
      · refine pairwise_append_of hEsegNd ?_ ?_
        · exact List.Pairwise.cons (fun a' ha' => absurd ha' List.not_mem_nil) List.Pairwise.nil
        · intro a ha b hb
          have hba : b = arcAt s tRe := mem_singleton_eq hb
          rw [hba]
          exact fun hse => hreVsEseg a ha (sameEdge_symm hse)
    · intro a ha b hb
      rcases List.mem_cons.mp hb with h | h
      · rw [h]
        exact fun hse => hexitVsE0 a ha (sameEdge_symm hse)
      · rcases List.mem_append.mp h with h' | h'
        · exact not_sameEdge_of_out (Or.inl (hE0inW a ha).1) (hEsegOut b h')
        · have hba : b = arcAt s tRe := mem_singleton_eq h'
          rw [hba]
          exact fun hse => hreVsE0 a ha (sameEdge_symm hse)
  have hEallUsed : ∀ e ∈ Eall, arcUsedUpTo s N e := by
    intro e he
    have he' : e ∈ E0 ++ (arcAt s tEx :: (Eseg ++ [arcAt s tRe])) := he
    rcases List.mem_append.mp he' with h | h
    · exact hE0used e h
    · rcases List.mem_cons.mp h with h' | h'
      · rw [h']
        exact arcUsedUpTo_of_step s N (by omega)
      · rcases List.mem_append.mp h' with h'' | h''
        · exact hEsegUsed e h''
        · have hba : e = arcAt s tRe := mem_singleton_eq h''
          rw [hba]
          exact arcUsedUpTo_of_step s N (by omega)
  have hEallInW : ∀ e ∈ Eall, e.1 ∈ W ∧ e.2 ∈ W := by
    intro e he
    have he' : e ∈ E0 ++ (arcAt s tEx :: (Eseg ++ [arcAt s tRe])) := he
    rcases List.mem_append.mp he' with h | h
    · obtain ⟨h1, h2⟩ := hE0inW e h
      exact ⟨List.mem_append.mpr (Or.inl h1), List.mem_append.mpr (Or.inl h2)⟩
    · rcases List.mem_cons.mp h with h' | h'
      · rw [h']
        exact hexitInW
      · rcases List.mem_append.mp h' with h'' | h''
        · exact hEsegInW e h''
        · have hba : e = arcAt s tRe := mem_singleton_eq h''
          rw [hba]
          exact hreInW
  -- counts
  have hEallLen : Eall.length = E0.length + Eseg.length + 2 := by
    show (E0 ++ (arcAt s tEx :: (Eseg ++ [arcAt s tRe]))).length = E0.length + Eseg.length + 2
    simp [List.length_append]
    omega
  have hWLen : W.length = W0.length + Vseg.length := by
    show (W0 ++ Vseg).length = W0.length + Vseg.length
    simp [List.length_append]
  have hVsegLen : Vseg.length ≤ Eseg.length + 1 := VupTo_le_EupTo_succ _ _
  -- tree edges inject into `treeStepsIn`
  have htreeLe : (Eall.filter (isTreeEdge s N)).length ≤ (treeStepsIn s N W).length := by
    have hmapNodup : ((Eall.filter (isTreeEdge s N)).map (treeWit s N)).Nodup := by
      refine nodup_map_of_injOn (List.Nodup.sublist List.filter_sublist
        (nodup_of_pairwise_not_sameEdge hEallNd)) ?_
      intro e he f hf heq
      have heE : e ∈ Eall := (List.mem_filter.mp he).1
      have hfE : f ∈ Eall := (List.mem_filter.mp hf).1
      have heT : isTreeEdge s N e = true := (List.mem_filter.mp he).2
      have hfT : isTreeEdge s N f = true := (List.mem_filter.mp hf).2
      have hse : SameEdge (arcAt s (treeWit s N e)) e :=
        (treeWit_spec s N (isTreeEdge_spec s N heT)).2.2
      have hsf : SameEdge (arcAt s (treeWit s N f)) f :=
        (treeWit_spec s N (isTreeEdge_spec s N hfT)).2.2
      have hnowit : treeWit s N e = treeWit s N f := heq
      have hsame : SameEdge e f := by
        rw [hnowit] at hse
        exact sameEdge_trans (sameEdge_symm hse) hsf
      rcases Decidable.em (e = f) with h | h
      · exact h
      · exact absurd hsame (not_sameEdge_of_pairwise_mem hEallNd heE hfE h)
    have hmapMem : ∀ t ∈ ((Eall.filter (isTreeEdge s N)).map (treeWit s N)),
        t ∈ treeStepsIn s N W := by
      intro t ht
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      have heE : e ∈ Eall := (List.mem_filter.mp he).1
      have heT : isTreeEdge s N e = true := (List.mem_filter.mp he).2
      obtain ⟨htN, hfl, hse⟩ := treeWit_spec s N (isTreeEdge_spec s N heT)
      have hends := endpoints_mem_of_sameEdge hse (hEallInW e heE)
      unfold treeStepsIn
      refine List.mem_filter.mpr ⟨List.mem_range.mpr htN, ?_⟩
      rw [Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨hfl, decide_eq_true hends.1⟩, decide_eq_true hends.2⟩
    have hlen := length_le_length_of_nodup_subset hmapNodup hmapMem
    rwa [List.length_map] at hlen
  -- non-tree edges inject into the `qUsed` steps
  have hntLe : (Eall.filter (fun e => !isTreeEdge s N e)).length ≤ qUsed s N := by
    have hmapNodup : ((Eall.filter (fun e => !isTreeEdge s N e)).map (firstArc s N)).Nodup := by
      refine nodup_map_of_injOn (List.Nodup.sublist List.filter_sublist
        (nodup_of_pairwise_not_sameEdge hEallNd)) ?_
      intro e he f hf heq
      have heE : e ∈ Eall := (List.mem_filter.mp he).1
      have hfE : f ∈ Eall := (List.mem_filter.mp hf).1
      have hse : SameEdge (arcAt s (firstArc s N e)) e :=
        (firstArc_spec s N (hEallUsed e heE)).2.1
      have hsf : SameEdge (arcAt s (firstArc s N f)) f :=
        (firstArc_spec s N (hEallUsed f hfE)).2.1
      have hnowit : firstArc s N e = firstArc s N f := heq
      have hsame : SameEdge e f := by
        rw [hnowit] at hse
        exact sameEdge_trans (sameEdge_symm hse) hsf
      rcases Decidable.em (e = f) with h | h
      · exact h
      · exact absurd hsame (not_sameEdge_of_pairwise_mem hEallNd heE hfE h)
    have hmapMem : ∀ t ∈ ((Eall.filter (fun e => !isTreeEdge s N e)).map (firstArc s N)),
        t ∈ qList s N := by
      intro t ht
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      have heE : e ∈ Eall := (List.mem_filter.mp he).1
      have heN : isTreeEdge s N e = false := by
        have := (List.mem_filter.mp he).2
        simpa using this
      have huse := hEallUsed e heE
      unfold qList
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (firstArc_spec s N huse).1, ?_⟩
      rw [Bool.and_eq_true]
      refine ⟨firstEdgeAt_firstArc s N huse, ?_⟩
      rw [not_freshLand_firstArc s N huse heN]
      rfl
    have hlen := length_le_length_of_nodup_subset hmapNodup hmapMem
    rw [List.length_map] at hlen
    rw [qUsed_eq_qList]
    exact hlen
  -- final arithmetic
  have hW0ne : W0 ≠ [] := by
    intro hnil
    have hE0nil : E0 = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro e he
      have h1 := (hE0inW e he).1
      rw [hnil] at h1
      exact List.not_mem_nil h1
    rw [hE0nil] at hsurplus
    simp at hsurplus
  have hWne : W ≠ [] := by
    intro hnil
    have h' : W0 ++ Vseg = [] := hnil
    exact hW0ne (List.append_eq_nil_iff.mp h').1
  have hsplit := length_filter_add_filter Eall (isTreeEdge s N)
  have htreeForest : (Eall.filter (isTreeEdge s N)).length ≤ W.length - 1 :=
    Nat.le_trans htreeLe (forest_bound s N W hWnd hWne hWvis)
  rw [rUsedUpTo_eq_qUsed]
  omega

end LangtonsAnt.Round69
