/-
  r69_rank_forest.lean -- Round 69 (track C), part 2: the spanning-tree bound.

  The cycle rank of the finite-window used graph equals the number of "non-tree"
  edges w.r.t. the first-visit tree of the trajectory walk.  Everything reduces
  to one combinatorial statement:

      (forest_bound)  the tree edges with both endpoints in a deduplicated
                      vertex list `W` number at most `W.length - 1`.

  The proof uses the *first visit time* `fv` of a cell (least `t` with
  `pos_t = v`) and the fact that a first-visit (tree) edge goes from a cell to
  a cell with strictly larger `fv`.  Hence the child map is injective into `W`
  and misses the `fv`-minimal element of `W`.

  Pure Lean 4 core; no Mathlib, no `sorry`, no `native_decide`.
-/
import r69_rank_defs

namespace LangtonsAnt.Round69

open LangtonsAnt
open LangtonsAnt.Round62
open LangtonsAnt.Round63
open LangtonsAnt.Round67
open LangtonsAnt.Round68
open Classical

/-! ## 1. Least and greatest witnesses -/

/-- Well-ordering of `Nat`, constructively. -/
theorem exists_least_of_exists {P : Nat → Prop} (h : ∃ t, P t) :
    ∃ t, P t ∧ ∀ u < t, ¬ P u := by
  have key : ∀ n, P n → ∃ t, P t ∧ ∀ u < t, ¬ P u := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hlt : ∃ u < n, P u
      · obtain ⟨u, hu, hPu⟩ := hlt
        exact ih u hu hPu
      · exact ⟨n, hn, fun u hu hPu => hlt ⟨u, hu, hPu⟩⟩
  obtain ⟨t, ht⟩ := h
  exact key t ht

/-- A greatest witness below a bound, constructively. -/
theorem exists_greatest_le {P : Nat → Prop} (N : Nat) (h : ∃ t, t ≤ N ∧ P t) :
    ∃ t, t ≤ N ∧ P t ∧ ∀ u, u ≤ N → P u → u ≤ t := by
  induction N with
  | zero =>
    obtain ⟨u, hu, hPu⟩ := h
    have hu0 : u = 0 := by omega
    subst hu0
    exact ⟨0, Nat.le_refl 0, hPu, fun v hv _ => hv⟩
  | succ n ih =>
    by_cases hPn : P (n + 1)
    · exact ⟨n + 1, Nat.le_refl _, hPn, fun v hv _ => hv⟩
    · obtain ⟨u, hu, hPu⟩ := h
      have hu' : u ≤ n := by
        rcases Nat.lt_or_ge u (n + 1) with hlt | hge
        · omega
        · have hEq : u = n + 1 := by omega
          rw [hEq] at hPu
          exact absurd hPu hPn
      obtain ⟨t, htle, hPt, hmax⟩ := ih ⟨u, hu', hPu⟩
      refine ⟨t, by omega, hPt, ?_⟩
      intro v hv hPv
      refine hmax v ?_ hPv
      rcases Nat.lt_or_ge v (n + 1) with hlt | hge
      · omega
      · have hEq : v = n + 1 := by omega
        exact absurd (hEq ▸ hPv) hPn

/-! ## 2. First visit times -/

/-- The first time the ant visits `v` (junk value `0` if `v` is never visited). -/
noncomputable def fv (s : State) (N : Nat) (v : Point) : Nat :=
  if h : visitedUpTo s N v then Classical.choose (exists_least_of_exists h) else 0

theorem fv_spec (s : State) (N : Nat) {v : Point} (h : visitedUpTo s N v) :
    fv s N v ≤ N ∧ (run s (fv s N v)).pos = v ∧
      ∀ u < fv s N v, (run s u).pos ≠ v := by
  unfold fv
  rw [dite_eq_left h]
  have hspec := Classical.choose_spec (exists_least_of_exists h)
  refine ⟨hspec.1.1, hspec.1.2, ?_⟩
  intro u hu hcon
  exact hspec.2 u hu ⟨by omega, hcon⟩

theorem fv_le (s : State) (N : Nat) {v : Point} (h : visitedUpTo s N v) :
    fv s N v ≤ N := (fv_spec s N h).1

theorem fv_visit (s : State) (N : Nat) {v : Point} (h : visitedUpTo s N v) :
    (run s (fv s N v)).pos = v := (fv_spec s N h).2.1

theorem fv_min (s : State) (N : Nat) {v : Point} (h : visitedUpTo s N v)
    {u : Nat} (_hu : u ≤ N) (hpos : (run s u).pos = v) : fv s N v ≤ u :=
  Nat.le_of_not_lt (fun hlt => (fv_spec s N h).2.2 u hlt hpos)

/-- A fresh landing at step `t` is the first visit of its target at time `t+1`. -/
theorem fv_freshLand (s : State) (N : Nat) {t : Nat} (ht : t + 1 ≤ N)
    (h : freshLand s t = true) :
    fv s N (run s (t + 1)).pos = t + 1 := by
  have hvis : visitedUpTo s N (run s (t + 1)).pos := ⟨t + 1, ht, rfl⟩
  have hle : fv s N (run s (t + 1)).pos ≤ t + 1 :=
    fv_min s N hvis ht rfl
  have hge : t + 1 ≤ fv s N (run s (t + 1)).pos :=
    Nat.le_of_not_lt (fun hlt => freshLand_imp_visited s h hlt (fv_visit s N hvis))
  omega

/-- A first-visit (tree) edge strictly increases the first visit time. -/
theorem fv_freshLand_lt (s : State) (N : Nat) {t : Nat} (ht : t + 1 ≤ N)
    (h : freshLand s t = true) :
    fv s N (run s t).pos < fv s N (run s (t + 1)).pos := by
  have h1 : fv s N (run s (t + 1)).pos = t + 1 := fv_freshLand s N ht h
  have h2 : fv s N (run s t).pos ≤ t :=
    fv_min s N ⟨t, by omega, rfl⟩ (by omega) rfl
  omega

/-! ## 3. Minimum of a nonempty list -/

/-- Minimum of a list with respect to a `Nat`-valued function (constructive). -/
def minElemAux {α : Type} (f : α → Nat) : α → List α → α
  | a, [] => a
  | a, x :: t => if f x < f a then minElemAux f x t else minElemAux f a t

theorem minElemAux_spec {α : Type} (f : α → Nat) :
    ∀ (l : List α) (a : α),
      minElemAux f a l ∈ a :: l ∧ ∀ b ∈ a :: l, f (minElemAux f a l) ≤ f b := by
  intro l
  induction l with
  | nil =>
    intro a
    refine ⟨List.mem_cons_self, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact Nat.le_refl _
    · exact absurd hb' List.not_mem_nil
  | cons x t ih =>
    intro a
    unfold minElemAux
    by_cases hlt : f x < f a
    · rw [ite_eq_left hlt]
      obtain ⟨hmem, hmin⟩ := ih x
      refine ⟨List.mem_cons_of_mem a hmem, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with heq | hb'
      · rw [heq]
        have h1 := hmin x List.mem_cons_self
        omega
      · exact hmin b hb'
    · rw [ite_eq_right hlt]
      obtain ⟨hmem, hmin⟩ := ih a
      have hmem' : minElemAux f a t ∈ a :: x :: t := by
        rcases List.mem_cons.mp hmem with heq | h'
        · rw [heq]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (List.mem_cons_of_mem x h')
      refine ⟨hmem', ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with heq | hb'
      · exact heq ▸ hmin a List.mem_cons_self
      · rcases List.mem_cons.mp hb' with heq2 | hb''
        · rw [heq2]
          have h1 := hmin a List.mem_cons_self
          omega
        · exact hmin b (List.mem_cons_of_mem a hb'')

/-- A nonempty vertex list has an `fv`-minimal element. -/
theorem exists_fv_min (s : State) (N : Nat) {W : List Point} (hne : W ≠ [])
    (hvis : ∀ v ∈ W, visitedUpTo s N v) :
    ∃ a, a ∈ W ∧ ∀ b ∈ W, fv s N a ≤ fv s N b := by
  cases W with
  | nil => exact absurd rfl hne
  | cons x t =>
    obtain ⟨hmem, hmin⟩ := minElemAux_spec (fv s N) t x
    exact ⟨minElemAux (fv s N) x t, hmem, hmin⟩

/-! ## 4. Generic list length bounds -/

theorem length_le_one_of_nodup_of_all_eq {α : Type} {l : List α} {a : α}
    (hnd : l.Nodup) (hall : ∀ x ∈ l, x = a) : l.length ≤ 1 := by
  match l with
  | [] => simp
  | [_] => simp
  | x :: y :: t =>
    have h1 : x = a := hall x List.mem_cons_self
    have h2 : y = a := hall y (List.mem_cons_of_mem x List.mem_cons_self)
    have h3 : x ∉ y :: t := (List.nodup_cons.mp hnd).1
    exact False.elim (h3 (h1.trans h2.symm ▸ List.mem_cons_self))

/-- A deduplicated list of elements of `l` is no longer than `l`. -/
theorem length_le_length_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ {w l : List α}, w.Nodup → (∀ a ∈ w, a ∈ l) → w.length ≤ l.length := by
  intro w l
  induction l generalizing w with
  | nil =>
    intro hnd hsub
    have hw : w = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro a ha
      exact List.not_mem_nil (hsub a ha)
    simp [hw]
  | cons x t ih =>
    intro hnd hsub
    have hsplit : w.length
        = (w.filter (fun a => decide (a = x))).length
          + (w.filter (fun a => !decide (a = x))).length := by
      have hft : (w.filter (fun _ => true)) = w :=
        List.filter_eq_self.mpr (fun a _ => rfl)
      have h := countP_split w (fun _ => true) (fun a => decide (a = x))
      simp only [Bool.true_and, List.countP_eq_length_filter, hft] at h
      exact h
    have hone : (w.filter (fun a => decide (a = x))).length ≤ 1 := by
      refine length_le_one_of_nodup_of_all_eq (a := x)
        (List.Nodup.sublist List.filter_sublist hnd) ?_
      intro a ha
      exact of_decide_eq_true (List.mem_filter.mp ha).2
    have hnd' : (w.filter (fun a => !decide (a = x))).Nodup :=
      List.Nodup.sublist List.filter_sublist hnd
    have hsub' : ∀ a ∈ w.filter (fun a => !decide (a = x)), a ∈ t := by
      intro a ha
      obtain ⟨haw, hax⟩ := List.mem_filter.mp ha
      have hax' : ¬ (a = x) := by simpa using hax
      rcases List.mem_cons.mp (hsub a haw) with h | h
      · exact absurd h hax'
      · exact h
    have ih' := ih hnd' hsub'
    show w.length ≤ t.length + 1
    omega

/-- Dropping one element of a deduplicated list drops its length by one. -/
theorem length_filter_ne {α : Type} [DecidableEq α] :
    ∀ {l : List α} {a : α}, l.Nodup → a ∈ l →
      (l.filter (fun y => decide (y ≠ a))).length = l.length - 1 := by
  intro l
  induction l with
  | nil => intro a _ ha; exact absurd ha List.not_mem_nil
  | cons x t ih =>
    intro a hnd ha
    have hnd' : t.Nodup := (List.nodup_cons.mp hnd).2
    by_cases hx : x = a
    · have hat : x ∉ t := (List.nodup_cons.mp hnd).1
      have hcond : decide (x ≠ a) = false := decide_eq_false (fun hc => hc hx)
      have hfil : (t.filter (fun y => decide (y ≠ a))) = t := by
        rw [List.filter_eq_self]
        intro y hy
        exact decide_eq_true (fun hc => hat ((hc.trans hx.symm) ▸ hy))
      rw [List.filter_cons, ite_eq_right (by show ¬(decide (x ≠ a) = true); rw [hcond]; simp),
        hfil]
      simp
    · have ha' : a ∈ t := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h.symm hx
        · exact h
      have hcond : decide (x ≠ a) = true := decide_eq_true hx
      rw [List.filter_cons, ite_eq_left (by show (decide (x ≠ a) = true); exact hcond),
        List.length_cons, ih hnd' ha']
      simp only [List.length_cons]
      have hpos : 0 < t.length := List.length_pos_iff_exists_mem.mpr ⟨a, ha'⟩
      omega

/-! ## 5. The spanning-tree (forest) bound -/

/-- The steps of the window that are tree edges with both endpoints in `W`. -/
def treeStepsIn (s : State) (N : Nat) (W : List Point) : List Nat :=
  (List.range N).filter (fun t =>
    freshLand s t && decide ((run s t).pos ∈ W) && decide ((run s (t + 1)).pos ∈ W))

theorem treeStepsIn_spec (s : State) (N : Nat) (W : List Point) {t : Nat}
    (h : t ∈ treeStepsIn s N W) :
    t < N ∧ freshLand s t = true ∧ (run s t).pos ∈ W ∧ (run s (t + 1)).pos ∈ W := by
  obtain ⟨ht, hcond⟩ := List.mem_filter.mp h
  rw [Bool.and_eq_true, Bool.and_eq_true] at hcond
  exact ⟨List.mem_range.mp ht, hcond.1.1, of_decide_eq_true hcond.1.2,
    of_decide_eq_true hcond.2⟩

/-- **Forest bound.**  The tree edges of the trajectory walk whose two endpoints
both lie in a deduplicated vertex list `W` are at most `|W| - 1`. -/
theorem forest_bound (s : State) (N : Nat) (W : List Point)
    (hW : W.Nodup) (hne : W ≠ []) (hvis : ∀ v ∈ W, visitedUpTo s N v) :
    (treeStepsIn s N W).length ≤ W.length - 1 := by
  obtain ⟨a₀, ha₀W, ha₀min⟩ := exists_fv_min s N hne hvis
  have hLpair : (treeStepsIn s N W).Pairwise (· < ·) :=
    List.Pairwise.sublist List.filter_sublist List.pairwise_lt_range
  have hmiss : ∀ t ∈ treeStepsIn s N W, (run s (t + 1)).pos ≠ a₀ := by
    intro t ht heq
    obtain ⟨htN, htf, htw, -⟩ := treeStepsIn_spec s N W ht
    have h1 : fv s N a₀ ≤ fv s N (run s t).pos := ha₀min _ htw
    have h2 : fv s N (run s t).pos < fv s N (run s (t + 1)).pos :=
      fv_freshLand_lt s N (by omega) htf
    rw [heq] at h2
    omega
  have hndmap : ((treeStepsIn s N W).map (fun t => (run s (t + 1)).pos)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hs : (treeStepsIn s N W)[i] < (treeStepsIn s N W)[j] :=
      (List.pairwise_iff_getElem.mp hLpair) i j hi hj hij
    obtain ⟨-, hf, -, -⟩ := treeStepsIn_spec s N W (List.getElem_mem hj)
    intro heq
    exact freshLand_imp_visited s hf (by omega) heq
  have hsub : ∀ v ∈ (treeStepsIn s N W).map (fun t => (run s (t + 1)).pos),
      v ∈ W.filter (fun x => decide (x ≠ a₀)) := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
    obtain ⟨-, -, -, htw⟩ := treeStepsIn_spec s N W ht
    exact List.mem_filter.mpr ⟨htw, decide_eq_true (hmiss t ht)⟩
  have hlen := length_le_length_of_nodup_subset hndmap hsub
  rw [List.length_map, length_filter_ne hW ha₀W] at hlen
  exact hlen

end LangtonsAnt.Round69
