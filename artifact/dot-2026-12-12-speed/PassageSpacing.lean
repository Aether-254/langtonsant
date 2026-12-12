import FinitePassage

/-!
# Packing short crossing stacks in a finite trace

No asymptotic hypothesis is used. The horizon M only bounds the times at
which two stacked passages could already have certified a periodic tail.
The key estimate controls *arbitrary* lists of cheap cuts by the width of
their interval of first-entry times; cuts need not be consecutive.
-/
namespace LangtonsAnt.FinitePassage
open EastExcursionReplay DiagonalStrip

/-- A path has not yet triggered the recentered two-cut test. -/
def DistinctThrough (s : State) (A : Int) (M : Nat) : Prop :=
  ∀ N ≤ M, ∀ X Y : Int, A ≤ X → X < Y → Y ≤ (run s N).pos.1 →
    ∀ H J : Int, key X H s N ≠ key Y J s N

private theorem least_exists {s : State} {X : Int} (h : ∃ t, East X (run s t)) :
    ∃ t, East X (run s t) ∧ ∀ j, j < t → ¬ East X (run s j) := by
  obtain ⟨T,ht⟩ := h
  obtain ⟨t,_,he,hm⟩ := least_witness (fun n => East X (run s n)) T ht
  exact ⟨t,he,hm⟩

/-- First time on or to the east of cut X. Default 0 for an unreached cut. -/
noncomputable def first (s : State) (X : Int) : Nat := by
  classical
  exact if h : ∃ t, East X (run s t) then Classical.choose (least_exists h) else 0

theorem first_spec {s : State} {X : Int} {N : Nat} (h : X ≤ (run s N).pos.1) :
    first s X ≤ N ∧ East X (run s (first s X)) ∧
      ∀ j, j < first s X → ¬ East X (run s j) := by
  have hx : ∃ t, East X (run s t) := ⟨N,h⟩
  have hc := Classical.choose_spec (least_exists hx)
  unfold first
  rw [dite_eq_left hx]
  refine ⟨?_,hc⟩
  exact Nat.le_of_not_lt (fun hlt => hc.2 N hlt h)

theorem first_mono {s : State} {X Y : Int} {N : Nat}
    (hxy : X ≤ Y) (h : Y ≤ (run s N).pos.1) : first s X ≤ first s Y := by
  have h' := (first_spec h).2.1
  exact (first_spec (s := s) (N := first s Y) (Int.le_trans hxy h')).1

/-- There is a crossing after a westward observation if the ant ends east. -/
theorem crossing_after {s : State} {X : Int} {i N : Nat} (hi : i ≤ N)
    (hw : (run s i).pos.1 < X) (he : X ≤ (run s N).pos.1) :
    ∃ e, i ≤ e ∧ e < N ∧ Crossing X s e := by
  obtain ⟨k,hk,⟨hik,hke⟩,hm⟩ := least_witness (fun t => i ≤ t ∧ East X (run s t))
    N ⟨hi,he⟩
  have hlt : i < k := by
    by_cases h : i = k
    · subst k
      exact (Int.not_le.mpr hw hke).elim
    · omega
  obtain ⟨e,rfl⟩ : ∃ e, k = e+1 := ⟨k-1,by omega⟩
  exact ⟨e,by omega,by omega,fun h => hm e (by omega) ⟨by omega,h⟩,hke⟩

theorem stack_mono (s : State) (X : Int) {i N : Nat} (h : i ≤ N) :
    (stack X s i).length ≤ (stack X s N).length := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    rw [stack]
    split
    · rw [List.length_cons]; omega
    · exact ih

theorem stack_grows {s : State} {X : Int} {i N e : Nat}
    (hi : i ≤ e) (hn : e < N) (hc : Crossing X s e) :
    (stack X s i).length < (stack X s N).length := by
  have h₁ := stack_mono s X hi
  have h₂ := stack_mono s X (show e+1 ≤ N by omega)
  rw [stack, ite_eq_left ⟨Int.lt_of_not_ge hc.1,hc.2⟩, List.length_cons] at h₂
  omega

theorem stack_height_mem {s : State} {X h : Int} {N : Nat} (hh : h ∈ stack X s N) :
    ∃ e, e < N ∧ Crossing X s e ∧ height s e = h := by
  induction N with
  | zero => simp [stack] at hh
  | succ n ih =>
    have old (h' : h ∈ stack X s n) : ∃ e, e < n+1 ∧ Crossing X s e ∧ height s e = h := by
      obtain ⟨e,he,hc,hh'⟩ := ih h'
      exact ⟨e,by omega,hc,hh'⟩
    rw [stack] at hh
    split at hh
    · rename_i hc
      rcases List.mem_cons.mp hh with h | h
      · exact ⟨n,by omega,⟨Int.not_le.mpr hc.1,hc.2⟩,h.symm⟩
      · exact old h
    · exact old hh

private theorem weight_change (s : State) (i j : Nat) (h : i ≤ j) :
    -(j-i : Int) ≤ weight (run s j).pos - weight (run s i).pos ∧
    weight (run s j).pos - weight (run s i).pos ≤ (j-i : Int) := by
  induction h with
  | refl => omega
  | @step j hj ih =>
    have hs : weight (run s j).pos - 1 ≤ weight (run s (j+1)).pos ∧
        weight (run s (j+1)).pos ≤ weight (run s j).pos + 1 := by
      change _ ≤ weight (move (run s j).pos (run s (j+1)).dir) ∧
        weight (move (run s j).pos (run s (j+1)).dir) ≤ _
      cases (run s (j+1)).dir <;> simp [move,weight] <;> omega
    rw [show j.succ = j+1 by rfl]
    omega

def Late (s : State) (N i : Nat) (X : Int) : Prop :=
  ∃ e, i ≤ e ∧ e < N ∧ Crossing X s e

theorem Late.up {s : State} {N i : Nat} {X Y : Int} (hl : Late s N i X)
    (hxy : X ≤ Y) (hy : Y ≤ (run s N).pos.1) : Late s N i Y := by
  obtain ⟨e,he,hen,hc⟩ := hl
  have hw : (run s e).pos.1 < X := Int.lt_of_not_ge hc.1
  obtain ⟨e',he',hen',hc'⟩ := crossing_after (s := s) (i := e) (by omega)
    (Int.lt_of_lt_of_le hw hxy) hy
  exact ⟨e',by omega,hen',hc'⟩

def letters (L : Nat) : List Int :=
  (List.range (2*L+1)).map fun n : Nat => (n : Int)-L

theorem key_short {s : State} {X : Int} {K L N : Nat}
    (hn : (stack X s N).length ≤ K) (hs : ¬ Late s N (first s X+L) X) :
    key X (weight (run s (first s X)).pos) s N ∈ words (letters L) K := by
  apply mem_words (by simpa only [key,List.length_map] using hn)
  intro h hh
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hh
  obtain ⟨e,he,hc,rfl⟩ := stack_height_mem hw
  have hlo := (first_spec (s := s) (X := X) (N := e+1) hc.2).1
  have hhi : e+1 ≤ first s X + L := by
    by_cases h : first s X+L ≤ e
    · exact (hs ⟨e,h,he,hc⟩).elim
    · omega
  have hb := weight_change s (first s X) (e+1) hlo
  unfold height
  apply List.mem_map.mpr
  refine ⟨(weight (run s (e+1)).pos - weight (run s (first s X)).pos + L).toNat,
    List.mem_range.mpr ?_,?_⟩ <;> omega

/-- Split a nodup list while retaining membership evidence in both pieces. -/
theorem split_list {α : Type} (xs : List α) (p : α → Prop) (h : xs.Nodup) :
    ∃ ys zs : List α, ys.Nodup ∧ zs.Nodup ∧ xs.length = ys.length + zs.length ∧
      (∀ x ∈ ys, x ∈ xs ∧ p x) ∧ (∀ x ∈ zs, x ∈ xs ∧ ¬ p x) := by
  classical
  let test := fun x => decide (p x)
  refine ⟨xs.filter test,xs.filter (fun x => !test x),List.filter_sublist.nodup h,
    List.filter_sublist.nodup h,?_,?_,?_⟩
  · clear h
    induction xs with
    | nil => simp
    | cons a xs ih =>
      by_cases h : test a = true <;> simp [h,ih] <;> omega
  · intro x hx
    simpa only [test, List.mem_filter, decide_eq_true_eq] using hx
  · intro x hx
    simpa [test] using hx

/-- A designated subset of already reached fresh cuts, of stack cost at
most K and with first-entry times between lo and hi. -/
def Cheap (s : State) (A : Int) (N K lo hi : Nat) (xs : List Int) : Prop :=
  ∀ X ∈ xs, A ≤ X ∧ X ≤ (run s N).pos.1 ∧ (stack X s N).length ≤ K ∧
    lo ≤ first s X ∧ first s X ≤ hi

theorem short_bound {s : State} {A : Int} {M N K lo hi L : Nat} {xs : List Int}
    (hD : DistinctThrough s A M) (hN : N ≤ M) (hn : xs.Nodup)
    (hc : Cheap s A N K lo hi xs) (hs : ∀ X ∈ xs, ¬ Late s N (first s X+L) X) :
    xs.length ≤ (words (letters L) K).length := by
  let f := fun X => key X (weight (run s (first s X)).pos) s N
  have inj {X Y} (hx : X ∈ xs) (hy : Y ∈ xs) (hne : X ≠ Y) : f X ≠ f Y := by
    obtain ⟨hxa,hxe,_⟩ := hc X hx
    obtain ⟨hya,hye,_⟩ := hc Y hy
    by_cases h : X < Y
    · exact hD _ hN X Y hxa h hye _ _
    · exact Ne.symm (hD _ hN Y X hya (by omega) hxe _ _)
  have hn' : (xs.map f).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.Pairwise.map (R := fun a b => f a ≠ f b) f (fun _ _ h => h)
    exact (List.nodup_iff_pairwise_ne.mp hn).imp_of_mem (fun ha hb hn => inj ha hb hn)
  have hsub : xs.map f ⊆ words (letters L) K := by
    intro y hy
    obtain ⟨X,hx,rfl⟩ := List.mem_map.mp hy
    exact key_short (hc X hx).2.2.1 (hs X hx)
  simpa only [List.length_map] using hn'.length_le_of_subset hsub

end LangtonsAnt.FinitePassage

