/-
  r69_rank_defs.lean -- Round 69 (track C), part 1: the finite-window used
  graph and its cycle rank.

  Nothing here is specific to the theta; this file sets up:

  * `SameEdge` : the undirected edge relation on arcs (`a = b` or `a` is the
    swap of `b`), with its equivalence-relation laws.
  * `firstVisitAt` / `freshLand` : `t` is the first time the ant is at a cell /
    the step `t` lands on a cell never visited before.
  * `firstEdgeAt` : the step `t` is the first traversal (in either orientation)
    of its undirected edge.
  * `vertsUpTo s N` / `edgesUpTo s N` : the deduplicated vertex and edge lists
    of the finite window `[0,N]` (pure Lean 4 core, no Mathlib).
  * `rUsedUpTo s N = E_N.length + 1 - V_N.length` and the `Int` version.

  All lists are built by filtering the index range, so their lengths *are* the
  counts we need, while the lists are still genuine deduplicated sets (we prove
  `Nodup` / pairwise-`¬SameEdge` and the membership characterisations).
-/
import Round68Theta

namespace LangtonsAnt.Round69

open LangtonsAnt
open LangtonsAnt.Round62
open LangtonsAnt.Round63
open LangtonsAnt.Round67
open LangtonsAnt.Round68

/-! ## 0. The undirected edge relation on arcs -/

/-- Two directed arcs are the two orientations of the same undirected edge. -/
def SameEdge (a b : Point × Point) : Prop := a = b ∨ a = (b.2, b.1)

instance sameEdgeDecidable (a b : Point × Point) : Decidable (SameEdge a b) := by
  dsimp only [SameEdge]
  infer_instance

theorem sameEdge_iff (a b : Point × Point) :
    SameEdge a b ↔ (a.1 = b.1 ∧ a.2 = b.2) ∨ (a.1 = b.2 ∧ a.2 = b.1) := by
  unfold SameEdge
  rcases a with ⟨x, y⟩
  rcases b with ⟨x', y'⟩
  simp [Prod.ext_iff]

theorem sameEdge_refl (a : Point × Point) : SameEdge a a := Or.inl rfl

theorem sameEdge_symm {a b : Point × Point} (h : SameEdge a b) : SameEdge b a := by
  rw [sameEdge_iff] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩

theorem sameEdge_swap (a : Point × Point) : SameEdge (a.2, a.1) a := Or.inr rfl

theorem sameEdge_trans {a b c : Point × Point} (h1 : SameEdge a b) (h2 : SameEdge b c) :
    SameEdge a c := by
  rw [sameEdge_iff] at h1 h2 ⊢
  rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h2 with ⟨f1, f2⟩ | ⟨f1, f2⟩
  · exact Or.inl ⟨e1.trans f1, e2.trans f2⟩
  · exact Or.inr ⟨e1.trans f1, e2.trans f2⟩
  · exact Or.inr ⟨e1.trans f2, e2.trans f1⟩
  · exact Or.inl ⟨e1.trans f2, e2.trans f1⟩

/-- `usedEdge` (Round 63) is symmetric, so it is an undirected edge relation. -/
theorem usedEdge_swap (s : State) {x y : Point} (h : usedEdge s x y) : usedEdge s y x :=
  usedEdge_symm s x y h

/-- An undirected used edge admits both orientations as `usedEdge`. -/
theorem usedEdge_of_sameEdge (s : State) {a b : Point × Point}
    (h : usedEdge s a.1 a.2) (hs : SameEdge b a) : usedEdge s b.1 b.2 := by
  rcases hs with hs | hs
  · rw [hs]; exact h
  · rw [hs]; exact usedEdge_swap s h

/-! ## 1. First visits and first traversals -/

/-- `t` is the first time the ant visits the cell `(run s t).pos`. -/
def firstVisitAt (s : State) (t : Nat) : Bool :=
  (List.range t).all (fun u => decide ((run s u).pos ≠ (run s t).pos))

/-- The step `t` lands on a cell never visited before (so `t+1` is a first visit). -/
def freshLand (s : State) (t : Nat) : Bool :=
  (List.range (t + 1)).all (fun u => decide ((run s u).pos ≠ (run s (t + 1)).pos))

theorem freshLand_eq_firstVisitAt (s : State) (t : Nat) :
    freshLand s t = firstVisitAt s (t + 1) := rfl

/-- The step `t` is the first traversal of its undirected edge. -/
def firstEdgeAt (s : State) (t : Nat) : Bool :=
  (List.range t).all (fun u => !decide (SameEdge (arcAt s u) (arcAt s t)))

theorem firstVisitAt_zero (s : State) : firstVisitAt s 0 = true := by
  unfold firstVisitAt
  simp

theorem freshLand_ne_self (s : State) (t : Nat) :
    (run s (t + 1)).pos ≠ (run s t).pos := by
  have h := move_ne_self (run s t).pos (turn ((run s t).board (run s t).pos) (run s t).dir)
  intro heq
  exact h (pos_succ_eq_move_turn s t ▸ heq)

theorem freshLand_imp_visited (s : State) {t u : Nat} (h : freshLand s t = true)
    (hu : u < t + 1) : (run s u).pos ≠ (run s (t + 1)).pos := by
  have h' := (List.all_eq_true.mp h) u (List.mem_range.mpr hu)
  exact of_decide_eq_true h'

theorem firstEdgeAt_spec (s : State) {t u : Nat} (h : firstEdgeAt s t = true)
    (hu : u < t) : ¬ SameEdge (arcAt s u) (arcAt s t) := by
  have h' := (List.all_eq_true.mp h) u (List.mem_range.mpr hu)
  simpa using h'

theorem firstEdgeAt_iff (s : State) (t : Nat) :
    firstEdgeAt s t = true ↔ ∀ u, u < t → ¬ SameEdge (arcAt s u) (arcAt s t) := by
  unfold firstEdgeAt
  rw [List.all_eq_true]
  constructor
  · intro h u hu
    have := h u (List.mem_range.mpr hu)
    simpa using this
  · intro h u hu
    have hu' : u < t := List.mem_range.mp hu
    have := h u hu'
    simpa using this

/-! ## 2. The deduplicated vertex and edge lists of the window -/

/-- The vertices visited during `[0,N]`, deduplicated (first-visit representatives). -/
def vertsUpTo (s : State) (N : Nat) : List Point :=
  ((List.range (N + 1)).filter (firstVisitAt s)).map (fun t => (run s t).pos)

/-- The undirected edges traversed during `[0,N)`, deduplicated (first-traversal
representatives, one per undirected edge). -/
def edgesUpTo (s : State) (N : Nat) : List (Point × Point) :=
  ((List.range N).filter (firstEdgeAt s)).map (fun t => arcAt s t)

/-- Number of distinct visited vertices. -/
def VupTo (s : State) (N : Nat) : Nat := (vertsUpTo s N).length

/-- Number of distinct used undirected edges. -/
def EupTo (s : State) (N : Nat) : Nat := (edgesUpTo s N).length

/-- Number of steps in `[0,N)` whose landing cell is new. -/
def landCount (s : State) (N : Nat) : Nat :=
  (List.range N).countP (freshLand s)

/-- Number of steps in `[0,N)` that are the first traversal of their undirected
edge **and** land on an already visited cell ("non-tree" edges). -/
def qUsed (s : State) (N : Nat) : Nat :=
  (List.range N).countP (fun t => firstEdgeAt s t && !freshLand s t)

/-- **Cycle rank of the finite-window used graph**: `E_N + 1 - V_N`. -/
def rUsedUpTo (s : State) (N : Nat) : Nat := EupTo s N + 1 - VupTo s N

/-- The `Int` version of the cycle rank, `E_N - V_N + 1`. -/
def rUsedUpToZ (s : State) (N : Nat) : Int := (EupTo s N : Int) - (VupTo s N : Int) + 1

/-- A cell is visited during `[0,N]`. -/
def visitedUpTo (s : State) (N : Nat) (v : Point) : Prop := ∃ t, t ≤ N ∧ (run s t).pos = v

/-! ## 3. Counting lemmas -/

theorem pairwise_filter_imp {α : Type} {l : List α} {p : α → Bool} {R S : α → α → Prop}
    (hR : l.Pairwise R)
    (h : ∀ a, a ∈ l → ∀ b, b ∈ l → R a b → p b = true → S a b) :
    (l.filter p).Pairwise S := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    have hp := List.pairwise_cons.mp hR
    have hta : ∀ b, b ∈ t → R a b := hp.1
    have hRt : t.Pairwise R := hp.2
    have ih' := ih hRt (by
      intro x hx y hy
      exact h x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
    by_cases hpa : p a = true
    · rw [List.filter_cons_of_pos hpa]
      refine List.pairwise_cons.mpr ⟨?_, ih'⟩
      intro b hb
      obtain ⟨hbt, hpb⟩ := List.mem_filter.mp hb
      exact h a (List.mem_cons_self) b (List.mem_cons_of_mem a hbt) (hta b hbt) hpb
    · rw [List.filter_cons_of_neg hpa]
      exact ih'

/-- Splitting a `countP` along a boolean predicate. -/
theorem countP_split (l : List α) (p q : α → Bool) :
    l.countP p = l.countP (fun a => p a && q a) + l.countP (fun a => p a && !q a) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.countP_cons, List.countP_cons (p := fun a => p a && q a),
      List.countP_cons (p := fun a => p a && !q a), ih]
    cases hp : p a <;> cases hq : q a <;> simp <;> omega

theorem countP_range_succ {p : Nat → Bool} (N : Nat) :
    (List.range (N + 1)).countP p
      = (List.range N).countP (fun t => p (t + 1)) + (if p 0 = true then 1 else 0) := by
  rw [List.range_succ_eq_map, List.countP_cons, List.countP_map]
  simp only [Function.comp_def, Nat.succ_eq_add_one]

theorem VupTo_eq (s : State) (N : Nat) :
    VupTo s N = (List.range (N + 1)).countP (firstVisitAt s) := by
  unfold VupTo vertsUpTo
  rw [List.length_map, ← List.countP_eq_length_filter]

theorem EupTo_eq (s : State) (N : Nat) :
    EupTo s N = (List.range N).countP (firstEdgeAt s) := by
  unfold EupTo edgesUpTo
  rw [List.length_map, ← List.countP_eq_length_filter]

theorem VupTo_eq_landCount_add_one (s : State) (N : Nat) :
    VupTo s N = landCount s N + 1 := by
  rw [VupTo_eq, countP_range_succ]
  have h0 : (if firstVisitAt s 0 = true then 1 else 0) = 1 := by
    rw [firstVisitAt_zero]
    rfl
  rw [h0]
  unfold landCount
  rfl

/-- A fresh landing is the first traversal of its undirected edge. -/
theorem freshLand_imp_firstEdgeAt (s : State) {t : Nat}
    (h : freshLand s t = true) : firstEdgeAt s t = true := by
  rw [firstEdgeAt_iff]
  intro u hu hse
  rw [sameEdge_iff] at hse
  obtain ⟨e1, e2⟩ | ⟨e1, e2⟩ := hse
  · exact freshLand_imp_visited s h (by omega) e2
  · exact freshLand_imp_visited s h (by omega) e1

theorem countP_freshLand_eq_firstEdge (s : State) (N : Nat) :
    (List.range N).countP (fun t => firstEdgeAt s t && freshLand s t)
      = landCount s N := by
  apply List.countP_congr
  intro t ht
  show (firstEdgeAt s t && freshLand s t) = true ↔ freshLand s t = true
  rw [Bool.and_eq_true]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨freshLand_imp_firstEdgeAt s h, h⟩

theorem EupTo_eq_landCount_add_qUsed (s : State) (N : Nat) :
    EupTo s N = landCount s N + qUsed s N := by
  rw [EupTo_eq, countP_split, countP_freshLand_eq_firstEdge]
  rfl

/-- **The rank identity**: the cycle rank of the finite-window used graph is
exactly the number of non-tree edges of the trajectory walk. -/
theorem rUsedUpTo_eq_qUsed (s : State) (N : Nat) : rUsedUpTo s N = qUsed s N := by
  unfold rUsedUpTo
  rw [EupTo_eq_landCount_add_qUsed, VupTo_eq_landCount_add_one]
  omega

theorem rUsedUpToZ_eq_qUsed (s : State) (N : Nat) :
    rUsedUpToZ s N = (qUsed s N : Int) := by
  unfold rUsedUpToZ
  rw [EupTo_eq_landCount_add_qUsed, VupTo_eq_landCount_add_one]
  omega

theorem VupTo_le_EupTo_succ (s : State) (N : Nat) : VupTo s N ≤ EupTo s N + 1 := by
  rw [EupTo_eq_landCount_add_qUsed, VupTo_eq_landCount_add_one]
  omega

/-! ## 4. Membership and deduplication of the lists -/

theorem vertsUpTo_nodup (s : State) (N : Nat) : (vertsUpTo s N).Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  unfold vertsUpTo
  rw [List.pairwise_map]
  apply pairwise_filter_imp (R := (· < ·)) List.pairwise_lt_range
  intro a ha b hb hab hpb
  have h := (List.all_eq_true.mp hpb) a (List.mem_range.mpr hab)
  exact of_decide_eq_true h

theorem edgesUpTo_pairwise (s : State) (N : Nat) :
    (edgesUpTo s N).Pairwise (fun a b => ¬ SameEdge a b) := by
  unfold edgesUpTo
  rw [List.pairwise_map]
  apply pairwise_filter_imp (R := (· < ·)) List.pairwise_lt_range
  intro a ha b hb hab hpb
  exact firstEdgeAt_spec s hpb hab

theorem mem_vertsUpTo (s : State) (N : Nat) (v : Point) :
    v ∈ vertsUpTo s N → visitedUpTo s N v := by
  intro h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
  have ht' := (List.mem_filter.mp ht).1
  exact ⟨t, by have := List.mem_range.mp ht'; omega, rfl⟩

theorem mem_edgesUpTo (s : State) (N : Nat) (e : Point × Point) :
    e ∈ edgesUpTo s N → ∃ t, t < N ∧ firstEdgeAt s t = true ∧ arcAt s t = e := by
  intro h
  obtain ⟨t, ht, he⟩ := List.mem_map.mp h
  have ht' := List.mem_filter.mp ht
  exact ⟨t, List.mem_range.mp ht'.1, ht'.2, he⟩
