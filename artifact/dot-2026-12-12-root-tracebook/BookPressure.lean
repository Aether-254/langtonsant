import BookExact
import BookLines

/-!
# Temporal exterior cost of a fixed list

Each exceptional time buys at most one extra site in the cover
and at most one initial bit of the limited color. A full-block
charge can be repeated after running the board, with the identical
patch and no color assumption. A shorter end is paid only once.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook
open Picket.Time (Covers)
open Phase (outside)
open Mouth.Pocket.Ten (trace rangeSize)
noncomputable section

variable {s : State} {A F : List Point} {b : Bool} {m n q a K : Nat}

theorem augment (A : List Point) (s : State) (n : Nat) :
    ∃ B, B.length=outside A s n ∧ Covers s n (A++B) := by
  let L := Mouth.times (fun p => p∉A) s n
  refine ⟨L.map (trace s),List.length_map _,?_⟩
  intro i hi
  apply List.mem_append.mpr
  by_cases he : trace s i∈A
  · exact Or.inl he
  exact Or.inr (List.mem_map.mpr ⟨i,List.mem_filter.mpr
    ⟨List.mem_range.mpr hi,@decide_eq_true _ (Classical.propDecidable _) he⟩,rfl⟩)

theorem local_debt (hc : Verified) (hf : Sparse s A b F)
    (hm : A.length+outside A s n≤18) :
    n≤chart (A.length+outside A s n) (F.length+outside A s n) := by
  obtain ⟨B,hb,he⟩ := augment A s n
  apply upper hc hm (by rw [List.length_append,hb];exact Nat.le_refl _)
    (F:=F++B) (b:=b) (by rw [List.length_append,hb];exact Nat.le_refl _) _ he
  intro p hp ht
  apply List.mem_append.mpr
  exact (List.mem_append.mp hp).imp (fun hg => hf _ hg ht) id

theorem total_debt (hc : Verified) (ha : A.length≤m) (hm : m+outside A s n≤18) :
    n≤cap (m+outside A s n) := by
  obtain ⟨B,hb,he⟩ := augment A s n
  exact unrestricted hc hm (by rw [List.length_append,hb];omega) he

theorem block_fee (hc : Verified) (hm : m≤18) (ha : A.length≤m) (s : State) :
    gain m ≤ outside A s (width m) := by
  have hu := (shelf_bounds hm).2
  unfold gain
  by_cases ht : m+outside A s (width m)≤shelf m
  · have he := total_debt hc ha (Nat.le_trans ht hu)
    have hf := rows ht hu 7
    unfold width cap at *
    omega
  · omega

theorem pay (hc : Verified) (hm : m≤18)
    (hr : q*width m≤a*gain m) (hk : Price m q a K)
    (ha : A.length≤m) (s : State) (n : Nat) :
    q*n≤a*outside A s n+K := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases hn : width m≤n
    · have ht := ih (n-width m) (by unfold width at *;omega) (run s (width m))
      have hb := Nat.le_trans hr (Nat.mul_le_mul_left a (block_fee hc hm ha s))
      have he : outside A s n=outside A s (width m)+outside A (run s (width m)) (n-width m) := by
        conv => lhs;rw [←Nat.add_sub_of_le hn]
        exact Picket.Mesh.tally_add _ _ _ _
      have ht' := Nat.mul_le_mul_left q (Nat.le_of_eq (Nat.add_sub_of_le hn).symm)
      rw [Nat.mul_add] at ht'
      rw [he,Nat.mul_add]
      omega
    · by_cases he : m+outside A s n≤shelf m
      · exact Nat.le_trans
          (Nat.mul_le_mul_left q (total_debt hc ha (Nat.le_trans he (shelf_bounds hm).2)))
          (short_fee hm hr hk he)
      · have hv : gain m ≤ outside A s n := by unfold gain;omega
        exact Nat.le_trans (Nat.mul_le_mul_left q (Nat.le_of_not_ge hn))
          (Nat.le_trans hr (Nat.le_trans (Nat.mul_le_mul_left a hv) (Nat.le_add_right _ _)))

end
end LangtonsAnt.RangePower.Root.TraceBook
