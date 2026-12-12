import HammingStripe
import HammingCorner

/-!
# A fixed finite anchor grid for Hamming radius at most three

Select one hit and retain the coordinates of its discrepancies as
well as the bounded ranges of all hit heads. A new occupied x- or
y-coordinate needs two discrepancies by stripe pairing. Thus there
is at most one new coordinate per axis at any hit. Some closed
quadrant then contains only discrepancies in the fixed grid.
-/
namespace LangtonsAnt.Hamming
open BoardTrace

structure Anchor (s : State) (c : Board) (k : Nat) where
  time : Nat
  marks : List Point
  size : marks.length ≤ k
  cover : Covers (run s time).board c marks

namespace Anchor
variable {s : State} {c : Board} {k j : Nat} (a : Anchor s c k)

def headLine (b : Bool) : List Int :=
  (List.range (2*k+3)).map fun i : Nat => coord b (run s a.time).pos + (i:Int) - (k+1)

def line (b : Bool) : List Int := a.headLine b ++ a.marks.map (coord b)

def grid (xs ys : List Int) : List Point := xs.flatMap fun x => ys.map fun y => (x,y)

def cells := grid (a.line false) (a.line true)

def poses := grid (a.headLine false) (a.headLine true)

theorem hit : Ball c k (run s a.time) := ⟨a.marks,a.size,a.cover⟩

theorem line_length (b : Bool) : (a.line b).length ≤ 3*k+3 := by
  have := a.size
  simp only [line,headLine,List.length_append,List.length_map,List.length_range]
  omega

theorem grid_length (xs ys : List Int) : (grid xs ys).length = xs.length*ys.length := by
  unfold grid
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,
      Nat.add_comm]

theorem cells_length : a.cells.length ≤ (3*k+3)^2 := by
  rw [cells,grid_length,Nat.pow_two]
  exact Nat.mul_le_mul (a.line_length false) (a.line_length true)

theorem poses_length : a.poses.length = (2*k+3)^2 := by
  simp only [poses,grid_length,headLine,List.length_map,List.length_range,Nat.pow_two]

theorem grid_mem {xs ys : List Int} {p : Point} (hx : p.1 ∈ xs) (hy : p.2 ∈ ys) :
    p ∈ grid xs ys :=
  List.mem_flatMap.mpr ⟨p.1,hx,List.mem_map.mpr ⟨p.2,hy,rfl⟩⟩

theorem on_headLine (h : Ball c k (run s j)) (b : Bool) :
    coord b (run s j).pos ∈ a.headLine b := by
  have hx : (coord b (run s j).pos - coord b (run s a.time).pos).natAbs ≤ k+1 := by
    have ht := heads a.hit h
    cases b
    · exact ht.1
    · exact ht.2
  exact List.mem_map.mpr ⟨(coord b (run s j).pos - coord b (run s a.time).pos + (k+1)).toNat,
    List.mem_range.mpr (by omega),by omega⟩

theorem on_grid (h : Ball c k (run s j)) : (run s j).pos ∈ a.poses :=
  grid_mem (a.on_headLine h false) (a.on_headLine h true)

theorem on_line (h : Ball c k (run s j)) (b : Bool) :
    coord b (run s j).pos ∈ a.line b := List.mem_append.mpr (Or.inl (a.on_headLine h b))

theorem outside_clear (b : Bool) {p : Point} (hp : coord b p ∉ a.line b) :
    (run s a.time).board p = c p := by
  apply Classical.byContradiction
  intro h
  exact hp (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨p,a.cover p h,rfl⟩)))

theorem outside_pair (h : Ball c k (run s j)) (b : Bool) {p : Point}
    (hd : (run s j).board p ≠ c p) (hp : coord b p ∉ a.line b) :
    ∃ q, q ≠ p ∧ coord b q = coord b p ∧ (run s j).board q ≠ c q := by
  have ha : coord b (run s a.time).pos ≠ coord b p :=
    fun he => hp (he ▸ a.on_line a.hit b)
  have hb : coord b (run s j).pos ≠ coord b p := fun he => hp (he ▸ a.on_line h b)
  obtain ⟨q,hq,he,hf⟩ := stripe_pair_window s a.time j b p ha hb
    (by rw [a.outside_clear b hp];exact Ne.symm hd)
  rw [a.outside_clear b (p := q) (by rw [he];exact hp)] at hf
  exact ⟨q,hq,he,Ne.symm hf⟩

theorem outside_unique (hk : k ≤ 3) (h : Ball c k (run s j)) (b : Bool) {p q : Point}
    (hd : (run s j).board p ≠ c p) (hp : coord b p ∉ a.line b)
    (he : (run s j).board q ≠ c q) (hq : coord b q ∉ a.line b) :
    coord b p = coord b q := by
  apply Classical.byContradiction
  intro hn
  have := pair_cost h b p q hn hd he (a.outside_pair h b hd hp) (a.outside_pair h b he hq)
  omega

def side (positive : Bool) (x y : Int) : Prop := if positive then x ≤ y else y ≤ x

theorem good_side (hk : k ≤ 3) (h : Ball c k (run s j)) (b : Bool) :
    ∃ positive : Bool, ∀ p, (run s j).board p ≠ c p →
      side positive (coord b (run s j).pos) (coord b p) → coord b p ∈ a.line b := by
  by_cases hs : ∃ p, (run s j).board p ≠ c p ∧ coord b p ∉ a.line b ∧
      coord b (run s j).pos ≤ coord b p
  · obtain ⟨p,hd,hp,hx⟩ := hs
    have hn : coord b (run s j).pos ≠ coord b p := fun he => hp (he ▸ a.on_line h b)
    refine ⟨false,fun q he hy => ?_⟩
    apply Classical.byContradiction
    intro hq
    have := a.outside_unique hk h b hd hp he hq
    change coord b q ≤ coord b (run s j).pos at hy
    omega
  · exact ⟨true,fun p hd hx => Classical.byContradiction fun hp => hs ⟨p,hd,hp,hx⟩⟩

theorem good_quadrant (hk : k ≤ 3) (h : Ball c k (run s j)) :
    ∃ r, ∀ p, (run s j).board p ≠ c p → Quadrant r (run s j).pos p → p ∈ a.cells := by
  obtain ⟨x,hx⟩ := a.good_side hk h false
  obtain ⟨y,hy⟩ := a.good_side hk h true
  have hr : ∃ r, ∀ p, Quadrant r (run s j).pos p →
      side x (run s j).pos.1 p.1 ∧ side y (run s j).pos.2 p.2 := by
    cases x <;> cases y
    · exact ⟨.south,by simp [Quadrant,rotatePoint,side]⟩
    · exact ⟨.east,by simp [Quadrant,rotatePoint,side,and_comm]⟩
    · exact ⟨.west,by simp [Quadrant,rotatePoint,side,and_comm]⟩
    · exact ⟨.north,by simp [Quadrant,rotatePoint,side]⟩
  obtain ⟨r,hr⟩ := hr
  exact ⟨r,fun p hp hq => grid_mem (hx p hp (hr p hq).1) (hy p hp (hr p hq).2)⟩

end Anchor
end LangtonsAnt.Hamming
