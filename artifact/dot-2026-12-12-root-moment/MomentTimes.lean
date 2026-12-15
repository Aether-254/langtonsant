import GapPrice

/-!
# Interarrival times for an arbitrary selected subsequence of visits

The list records actual times in increasing order. Gaps are raw
time differences, not the number of intervening non-visits.
-/

namespace LangtonsAnt.RangePower.Root.Shift.Return
open DiagonalStrip (visitTimes)

structure Hits (s : State) (p : Point) (xs : List Nat) : Prop where
  order : xs.Pairwise (· < ·)
  at_site : ∀ i ∈ xs, (run s i).pos=p

def gaps : List Nat → List Nat
  | [] => []
  | [_] => []
  | i::j::xs => (j-i)::gaps (j::xs)

variable {s : State} {p : Point} {xs : List Nat} {i j m n : Nat}

theorem full (s : State) (p : Point) (n : Nat) : Hits s p (visitTimes s p n) := by
  refine ⟨List.pairwise_lt_range.filter _,?_⟩
  intro i hi
  exact of_decide_eq_true (List.mem_filter.mp hi).2

theorem Hits.first (h : Hits s p (i::xs)) : (run s i).pos=p :=
  h.at_site _ List.mem_cons_self

theorem Hits.lt (h : Hits s p (i::j::xs)) : i<j :=
  (List.pairwise_cons.mp h.order).1 _ List.mem_cons_self

theorem Hits.rest (h : Hits s p (i::xs)) : Hits s p xs :=
  ⟨h.order.tail,fun _ hj => h.at_site _ (List.mem_cons_of_mem _ hj)⟩

theorem Hits.before (h : Hits s p (i::xs)) (hj : j ∈ i::xs) : i≤j := by
  rcases List.mem_cons.mp hj with he|he
  · exact Nat.le_of_eq he.symm
  · exact Nat.le_of_lt ((List.pairwise_cons.mp h.order).1 _ he)

theorem Hits.extend (h : Hits s p (j::xs)) (hi : (run s i).pos=p) (hl : i<j) :
    Hits s p (i::j::xs) := by
  refine ⟨List.pairwise_cons.mpr ⟨fun _ ht => Nat.lt_of_lt_of_le hl (h.before ht),h.order⟩,?_⟩
  intro k hk
  rcases List.mem_cons.mp hk with rfl|ht
  · exact hi
  · exact h.at_site _ ht

theorem gap_count (i : Nat) (xs : List Nat) : (gaps (i::xs)).length=xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons j xs ih => simp [gaps,ih j]

theorem cycle (s : State) (m : Nat) (h : (run s m).pos=s.pos) : m=4*(m/4) := by
  have hm : m=2*(m/2) := by
    by_cases hh : m=2*(m/2)
    · exact hh
    · have ht := Lines.odd_return s (m/2)
      rw [show 2*(m/2)+1=m by omega] at ht
      exact False.elim (ht h)
  have ht := (paired s (m/2)).2.2.2.2
  rw [←hm,h] at ht
  omega

theorem Hits.clock (h : Hits s p xs) : ∀ d ∈ gaps xs, 0<d ∧ d=4*(d/4) := by
  induction xs with
  | nil => simp [gaps]
  | cons i xs ih =>
    cases xs with
    | nil => simp [gaps]
    | cons j xs =>
      intro d hd
      rw [gaps] at hd
      rcases List.mem_cons.mp hd with rfl|ht
      · have hl := h.lt
        refine ⟨by omega,cycle (run s i) _ ?_⟩
        rw [←run_add,Nat.add_sub_of_le (by omega : i≤j),h.first,h.rest.first]
      · exact ih h.rest d ht

theorem Hits.count (h : Hits s p (i::xs)) (hm : ∀ k ∈ i::xs, k≤m) :
    (i::xs).length ≤ visits (run s i) (m-i+1) p := by
  let ys := (i::xs).map (fun j => j-i)
  have hn : ys.Nodup := by
    apply List.pairwise_map.mpr
    apply h.order.imp_of_mem
    intro j k hj hk hl
    have := h.before hj
    omega
  have hs : ys ⊆ visitTimes (run s i) p (m-i+1) := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    have he := hm k hk
    have hl := h.before hk
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by omega),?_⟩
    simp [←run_add,Nat.add_sub_of_le hl,h.at_site _ hk]
  simpa only [ys,List.length_map,visits] using hn.length_le_of_subset hs

end LangtonsAnt.RangePower.Root.Shift.Return
