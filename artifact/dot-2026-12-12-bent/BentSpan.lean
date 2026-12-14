import BentWindows

/-!
# Joint charge on the two sides of the initial row
-/

namespace LangtonsAnt.Bent
open Mouth.Pocket.Ten (trace)

variable {R n : Nat} {S : Point → Prop} {s : State}

private theorem height {f : Nat → Int} {g : Nat → Prop} {z : Int}
    (hr : 0<R)
    (h : ∀ y, f 0<y → y+R≤f n → ∃ i, i<n ∧ y≤f i ∧ f i<y+R ∧ g i)
    (hz : f 0<z) (q : List Int)
    (hc : ∀ i, i<n → z≤f i → g i → f i∈q) :
    f n<z+(R:Int)*((q.length:Int)+1) := by
  suffices ∀ m : Nat, q.length=m → f n<z+(R:Int)*((m:Int)+1) from this _ rfl
  intro m
  induction m generalizing z q with
  | zero =>
    intro hm
    by_cases he : z+R≤f n
    · obtain ⟨i,hi,hl,_,hg⟩ := h z hz he
      have := hc i hi hl hg
      rw [List.length_eq_zero_iff.mp hm] at this
      contradiction
    simp only [Int.natCast_zero,Int.zero_add,Int.mul_one]
    omega
  | succ m ih =>
    intro hm
    by_cases he : z+R≤f n
    · obtain ⟨i,hi,hl,hu,hg⟩ := h z hz he
      have hi' := hc i hi hl hg
      have hm' : (q.erase (f i)).length=m := by rw [List.length_erase_of_mem hi'];omega
      have := ih (z:=z+R) (by omega) (q.erase (f i)) (by
        intro j hj hjz hjg
        apply (List.mem_erase_of_ne (by omega : f j≠f i)).mpr
        exact hc j hj (by omega) hjg) hm'
      rw [Int.natCast_succ,Int.mul_add (R:Int) _ 1,Int.mul_one]
      omega
    have := Int.mul_nonneg (show 0≤(R:Int) by omega) (show 0≤((m+1:Nat):Int) by omega)
    rw [Int.mul_add,Int.mul_one]
    omega

/-- The row cover is charged only once across both directions. All
positions up to and including the endpoint at time n are bounded. -/
theorem row_span (h : Windows R S) (rows : List Int)
    (hc : ∀ i, i<n → Paid S s i → (trace s i).2∈rows) :
    ∃ Y, ∀ i, i≤n → Y≤(trace s i).2 ∧ (trace s i).2<Y+↑(R*(rows.length+2)+1) := by
  let up := rows.filter fun y => decide (s.pos.2+1≤y)
  let down := (rows.map Neg.neg).filter fun y => decide (1-s.pos.2≤y)
  have hs : up.length+down.length≤rows.length := StripFive.Support.count_split s.pos.2 rows
  have hr : 0<R := by have := minimum h;omega
  refine ⟨s.pos.2-(R:Int)*((down.length:Int)+1),?_⟩
  intro i hi
  have hu := height (f:=fun t => (run s t).pos.2) (g:=Paid S s) (n:=i)
    (z:=s.pos.2+1) hr (fun _ hl hh => north h hl hh) (by simp;omega) up (by
      intro j hj hy hp
      exact List.mem_filter.mpr ⟨hc j (by omega) hp,decide_eq_true hy⟩)
  have hd := height (f:=fun t => -(run s t).pos.2) (g:=Paid S s) (n:=i)
    (z:=1-s.pos.2) hr (fun _ hl hh => south h hl hh) (by simp;omega) down (by
      intro j hj hy hp
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hc j (by omega) hp,rfl⟩,decide_eq_true hy⟩)
  have hm := Int.mul_le_mul_of_nonneg_left
    (show ((up.length:Int)+1)+((down.length:Int)+1)≤(rows.length:Int)+2 by omega)
    (show 0≤(R:Int) by omega)
  rw [Int.mul_add] at hm
  unfold trace
  have he : ((R*(rows.length+2)+1:Nat):Int)=(R:Int)*((rows.length:Int)+2)+1 := by
    simp only [Int.natCast_add,Int.natCast_mul]
    rfl
  rw [he]
  omega

end LangtonsAnt.Bent
