import RailFour

/-!
# Finite holes

A visit bound at any Hamming radius survives ignoring a fixed finite
list of sites, with a factor of at most two per ignored site.
-/
namespace LangtonsAnt.Hamming.Rails
open BoardTrace

def Mask (k : Nat) (c : Board) (xs : List Point) (s : State) : Prop :=
  ∃ ys : List Point, ys.length ≤ k ∧
    ∀ p, s.board p ≠ c p → p ∈ xs ∨ p ∈ ys

theorem mask_step {k : Nat} {c : Board} {xs : List Point} {q : Point} {s : State}
    (h : Mask k c (q::xs) s) : Mask k c xs s ∨ Mask k (flip c q) xs s := by
  obtain ⟨ys,hl,hc⟩ := h
  by_cases he : s.board q = c q
  · left
    refine ⟨ys,hl,fun p hp => ?_⟩
    rcases hc p hp with hm | hm
    · exact Or.inl ((List.mem_cons.mp hm).resolve_left (fun hq => hp (hq ▸ he)))
    · exact Or.inr hm
  · right
    refine ⟨ys,hl,fun p hp => ?_⟩
    by_cases hq : p = q
    · subst p
      rw [flip_same] at hp
      cases hs : s.board q <;> cases ht : c q <;> simp [hs,ht] at he hp
    · rw [flip_other _ hq] at hp
      exact (hc p hp).imp (fun hm => (List.mem_cons.mp hm).resolve_left hq) id

theorem mask_bound {k C : Nat}
    (h : ∀ c s n, count (Ball c k) s n ≤ C) (c : Board) (xs : List Point) (s : State) (n : Nat) :
    count (Mask k c xs) s n ≤ C * 2^xs.length := by
  induction xs generalizing c with
  | nil =>
    have he : Mask k c [] = Ball c k := by
      funext u
      simp [Mask,Ball,Covers]
    rw [he,List.length_nil,Nat.pow_zero,Nat.mul_one]
    exact h c s n
  | cons p xs ih =>
    have h := count_cases (s := s) (n := n) (P := Mask k c (p::xs))
      (Q := Mask k c xs) (R := Mask k (flip c p) xs) (fun _ _ hp => mask_step hp)
    have := ih c
    have := ih (flip c p)
    rw [List.length_cons,Nat.pow_succ,← Nat.mul_assoc]
    omega

theorem escape {k C : Nat}
    (h : ∀ c s n, count (Ball c k) s n ≤ C) (s : State) (c : Board) (xs : List Point) :
    ∃ T, ∀ n ≥ T, ∀ ys : List Point,
      (∀ p, p ∉ xs → (run s n).board p ≠ c p → p ∈ ys) → k+1 ≤ ys.length := by
  obtain ⟨T,hT⟩ := eventual_avoid (mask_bound h c xs s)
  refine ⟨T,fun n hn ys hy => Nat.lt_of_not_le fun hl => hT n hn ⟨ys,hl,?_⟩⟩
  intro p hp
  by_cases h : p ∈ xs
  · exact Or.inl h
  · exact Or.inr (hy p h hp)

end LangtonsAnt.Hamming.Rails

namespace LangtonsAnt.Hamming

theorem escaping_difference_five (s : State) (c : Board) (xs : List Point) :
    ∃ T, ∀ n ≥ T, ∀ ys : List Point,
      (∀ p, p ∉ xs → (run s n).board p ≠ c p → p ∈ ys) → 5 ≤ ys.length :=
  Rails.escape four_bound s c xs

end LangtonsAnt.Hamming
