import A323CutFreeMovingFloor

/-!
# An extensional interface for the uniform word census

The public tree does not contain the scratch module A296. No source text of
that module is assumed. Instead the renewal result is transferred to *any*
duplicate-free list with the same literal A219 membership specification,
regardless of enumeration order. A proof that a private list meets this
interface is still required before using the result on that list.
-/

namespace LangtonsAnt.A324

open A219 LangtonsAnt.A321 LangtonsAnt.A322 LangtonsAnt.A323

theorem words_complete {L : Nat} (w : Vector Bool L) : w ∈ words L := by
  induction L with
  | zero =>
    rw [Vector.eq_empty (xs := w)]
    exact List.mem_cons_self
  | succ L ih =>
    rw [words, List.mem_append]
    have e := Vector.push_pop_back w
    cases hb : w.back with
    | false =>
      rw [hb] at e
      exact Or.inl (List.mem_map.mpr ⟨w.pop, ih w.pop, e⟩)
    | true =>
      rw [hb] at e
      exact Or.inr (List.mem_map.mpr ⟨w.pop, ih w.pop, e⟩)

theorem push_nodup {L : Nat} (xs : List (Vector Bool L)) (b : Bool) (h : xs.Nodup) :
    (xs.map (·.push b)).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  exact h.imp (fun hne eq => hne (Vector.push_eq_push.mp eq).2)

theorem words_nodup (L : Nat) : (words L).Nodup := by
  induction L with
  | zero => simp [words]
  | succ L ih =>
    rw [words, List.nodup_append]
    refine ⟨push_nodup _ _ ih, push_nodup _ _ ih, ?_⟩
    intro a ha b hb e
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    exact Bool.noConfusion (Vector.push_eq_push.mp e).1

theorem list_nodup (n L : Nat) : (cutFreeList n L).Nodup :=
  List.Pairwise.filter _ (words_nodup L)

theorem list_spec (n L : Nat) (w : Vector Bool L) :
    w ∈ cutFreeList n L ↔
    ∀ k : Nat, 1 ≤ k → k < n →
      ¬ MatchAt k (pref k w.toList) (pref k w.toList) (pref k w.toList) (pref k w.toList) := by
  unfold cutFreeList cutFree
  rw [List.mem_filter, List.all_eq_true]
  constructor
  · rintro ⟨_, h⟩ k hk hn
    have hs := h k (List.mem_range.mpr hn)
    simpa [hk, hit] using hs
  · intro h
    refine ⟨words_complete w, ?_⟩
    intro k hk
    by_cases hk' : 1 ≤ k
    · simp [hk', hit, h k hk' (List.mem_range.mp hk)]
    · simp [hk']

/-- A constructive length comparison without choice or a finite-set library. -/
theorem length_le {α : Type} {xs ys : List α} (hd : xs.Nodup)
    (hm : ∀ x, x ∈ xs → x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x rest ih =>
    have hx : x ∈ ys := hm x List.mem_cons_self
    obtain ⟨a, b, e⟩ := List.append_of_mem hx
    subst ys
    obtain ⟨hne, hrest⟩ := List.nodup_cons.mp hd
    have hl := ih (ys := a ++ b) hrest (by
      intro y hy
      have h := hm y (List.mem_cons_of_mem _ hy)
      rw [List.mem_append, List.mem_cons] at h
      rw [List.mem_append]
      rcases h with ha | he | hb
      · exact Or.inl ha
      · exact False.elim (hne (he ▸ hy))
      · exact Or.inr hb)
    simp only [List.length_append, List.length_cons] at hl ⊢
    omega

/-- The count for *any* ordering of *exactly* the words excluding the
original uniform MatchAt tests below n. No equality of program definitions
or equality of order with the push-based enumeration is needed. -/
theorem interface (n L : Nat) (xs : List (Vector Bool L)) (hd : xs.Nodup)
    (hs : ∀ w, w ∈ xs ↔ ∀ k : Nat, 1 ≤ k → k < n →
      ¬ MatchAt k (pref k w.toList) (pref k w.toList) (pref k w.toList) (pref k w.toList)) :
    xs.length = freeCount (n-1) L ∧ 2^L ≤ max 1 (L/2) * xs.length := by
  have he (w : Vector Bool L) : w ∈ xs ↔ w ∈ cutFreeList n L :=
    (hs w).trans (list_spec n L w).symm
  have hl : xs.length = (cutFreeList n L).length :=
    Nat.le_antisymm (length_le hd (fun w => (he w).mp))
      (length_le (list_nodup n L) (fun w => (he w).mpr))
  rw [hl]
  exact ⟨cutFreeList_eq n L, moving_floor n L⟩

#print axioms words_complete
#print axioms push_nodup
#print axioms words_nodup
#print axioms list_nodup
#print axioms list_spec
#print axioms length_le
#print axioms interface

end LangtonsAnt.A324
