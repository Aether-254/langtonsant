import SignTraceLace

/-!
# Finite labels on return pairs

The labels may depend on the observed trajectory. They are assigned
to individual pairs consistently across all selected grids. A finite
cover list suffices; it need not have distinct entries.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace.Labels

open Bilateral Bilateral.Active Age

variable {α β : Type} {s : State} {P D T A B H G M n r k i j c : Nat}
  {xs ys zs : List (Nat × Nat)} {x y : Nat × Nat}
  {f : Nat × Nat → α} {L : List α} {u v : α}

def cart (xs : List α) (ys : List β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

theorem entry {as : List α} {bs : List β} {a : α} {b : β}
    (ha : a∈as) (hb : b∈bs) : (a,b)∈cart as bs :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

theorem cart_size (as : List α) (bs : List β) :
    (cart as bs).length=as.length*bs.length := by
  induction as with
  | nil => simp [cart]
  | cons a as ih =>
    rw [cart,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul,Nat.add_comm]
    exact congrArg (· + bs.length) ih

theorem common {R : α → Nat → Prop} (h : ∀ i, ∃ a∈L, R a i) :
    ∃ a, ∀ B, ∃ i, B≤i ∧ R a i := by
  apply Classical.byContradiction
  intro hn
  have hu (a : α) : ∃ B, ∀ i, B≤i → ¬R a i := by
    apply Classical.byContradiction
    intro hh
    apply hn
    refine ⟨a,?_⟩
    intro B
    apply Classical.byContradiction
    intro hf
    exact hh ⟨B,fun i hi he => hf ⟨i,hi,he⟩⟩
  obtain ⟨B,hb⟩ := Blink.union R L hu
  obtain ⟨a,ha,he⟩ := h B
  exact hb a ha B (Nat.le_refl _) he

variable [DecidableEq α]

def select (f : Nat × Nat → α) (u : α) (xs : List (Nat × Nat)) :=
  xs.filter (fun x => decide (f x=u))

theorem lengths (f : Nat × Nat → α) (u : α) (xs : List (Nat × Nat)) :
    (select f u xs).length+(xs.filter (fun x => decide (f x≠u))).length=xs.length := by
  unfold select
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons,List.filter_cons,List.length_cons]
    simp only [decide_eq_true_eq]
    by_cases he : f x=u
    · rw [ite_eq_left he,ite_eq_right (show ¬(f x≠u) from fun hn => hn he),List.length_cons]
      omega
    rw [ite_eq_right he,ite_eq_left he,List.length_cons]
    omega

theorem abundant (h : ∀ x∈xs, f x∈L) (hl : k*L.length<xs.length) :
    ∃ u∈L, k<(select f u xs).length := by
  induction L generalizing xs with
  | nil =>
    cases xs with
    | nil => simp at hl
    | cons x xs => have he := h x List.mem_cons_self;simp at he
  | cons u L ih =>
    by_cases he : k<(select f u xs).length
    · exact ⟨u,List.mem_cons_self,he⟩
    let ys := xs.filter (fun x => decide (f x≠u))
    have hu : ∀ x∈ys, f x∈L := by
      intro x hx
      obtain ⟨hh,hv⟩ := List.mem_filter.mp hx
      exact (List.mem_cons.mp (h x hh)).resolve_left (of_decide_eq_true hv)
    have hk : k*L.length<ys.length := by
      rw [List.length_cons,Nat.mul_succ] at hl
      have := lengths f u xs
      unfold ys
      omega
    obtain ⟨v,hv,hh⟩ := ih hu hk
    have hy : ys.Sublist xs := List.filter_sublist
    have ht : (select f v ys).Sublist (select f v xs) := hy.filter _
    exact ⟨v,List.mem_cons_of_mem _ hv,Nat.lt_of_lt_of_le hh ht.length_le⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace.Labels
