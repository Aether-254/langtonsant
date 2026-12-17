import SignHuntBlock

/-!
# Every late cut, with a lookahead fixed in advance

The input is exactly the all-limits infinite-supply property, not
a statement about the total number of black cells in the source.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Hunt

open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active
open Bilateral.Active.Focus Bilateral.Active.Compact LangtonsAnt.Onset
open LangtonsAnt.Onset.Cost

variable {s : State}

theorem criterion :
    (∀ z, Cluster s z → ¬Supply z) ↔
      ∀ k, ∃ N B, ∀ t, B≤t → Seen (k+1) (run s t) N := by
  unfold Cluster
  rw [unlimited]
  simp

theorem entries (h : ∀ z, Cluster s z → ¬Supply z) (k : Nat) :
    ∃ N B, ∀ t, B≤t → Found (k+1) (run s t) N := by
  obtain ⟨N,B,hb⟩ := criterion.mp h k
  exact ⟨N,B,fun t ht => (hb t ht).found⟩

theorem every (h : ∀ z, Cluster s z → ¬Supply z) (k m R L : Nat) :
    ∃ N B, ∀ t, B≤t → ∀ X : List Point, X.length≤m →
      ∃ xs : List Point, xs.Nodup ∧ k<xs.length ∧
        ∀ p∈xs, p∉X ∧ Refuge s t N R L p := by
  obtain ⟨N,B,hb⟩ := blocks (S:=fun _ => True) h k m R L
  exact ⟨N,B,fun t ht => hb t ht trivial⟩

theorem urgent (h : ∀ z, Cluster s z → ¬Supply z) (m R L : Nat) :
    ∃ N B, ∀ t, B≤t → ∀ X : List Point, X.length≤m →
      ∃ p, p∉X ∧ Refuge s t N R L p := by
  obtain ⟨N,B,hb⟩ := every h 0 m R L
  refine ⟨N,B,?_⟩
  intro t ht X hx
  obtain ⟨xs,_,hl,hh⟩ := hb t ht X hx
  cases xs with
  | nil => simp at hl
  | cons p xs => exact ⟨p,hh p (by simp)⟩

theorem exception (h : ∀ z, Cluster s z → ¬Supply z) (R L : Nat) :
    ∃ N B, ∀ t, B≤t → ∀ q : Point, ∃ p, p≠q ∧ Refuge s t N R L p := by
  obtain ⟨N,B,hb⟩ := urgent h 1 R L
  refine ⟨N,B,?_⟩
  intro t ht q
  obtain ⟨p,he,hp⟩ := hb t ht [q] (by simp)
  exact ⟨p,by simpa using he,hp⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Hunt
