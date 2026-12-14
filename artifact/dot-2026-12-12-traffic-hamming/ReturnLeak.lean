import ReturnPort

/-!
# Bounding edge traffic by row changes and upper visits

For a directed horizontal sweep, pay each possible drop in edge
traffic using a list of tokens at the intervening site. Tokens for
different sites cannot be reused. Both half-row sweeps are disjoint.
-/
namespace LangtonsAnt.Returns
open DiagonalStrip

def upperSites (s : State) (y : Int) : Nat → List Point
  | 0 => []
  | n+1 =>
    let p := (run s n).pos
    if p.2 = y+1 then (p.1,y) :: upperSites s y n else upperSites s y n

def upperTimes (s : State) (y : Int) (n : Nat) : List Nat :=
  (List.range n).filter fun t => decide ((run s t).pos.2 = y+1)

theorem upper_length (s : State) (y : Int) (n : Nat) :
    (upperSites s y n).length = (upperTimes s y n).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : (run s n).pos.2 = y+1 <;>
      simp [upperSites,upperTimes,List.range_succ,h] at ih ⊢ <;> omega

theorem upper_count (s : State) (x y : Int) (n : Nat) :
    (upperSites s y n).count (x,y) = (visitTimes s (x,y+1) n).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : (visitTimes s (x,y+1) (n+1)).length =
        (visitTimes s (x,y+1) n).length + tick (run s n) (x,y+1) := by
      by_cases h : (run s n).pos = (x,y+1) <;>
        simp [visitTimes,List.range_succ,tick,h]
    rw [he,← ih]
    by_cases h : (run s n).pos.2 = y+1 <;>
      simp [upperSites,List.count_cons,tick,Prod.ext_iff,h]

private theorem trim (p : Point) (xs : List Point) :
    (xs.filter fun q => !(q == p)).length + xs.count p = xs.length := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    by_cases h : q = p <;> simp [h] <;> omega

private theorem sweep (f : Nat → Nat) (p : Nat → Point)
    (hi : ∀ a b, p a = p b → a = b) (d : Nat) :
    ∀ i (xs : List Point), (∀ j ≥ i, f j ≤ f (j+1) + xs.count (p j)) →
      f i ≤ f (i+d) + xs.length := by
  induction d with
  | zero => intro i xs _;rw [Nat.add_zero];omega
  | succ d ih =>
    intro i xs hg
    have h := ih (i+1) (xs.filter fun q => !(q == p i)) (by
      intro j hj
      have hn : p j ≠ p i := fun h => by have := hi j i h;omega
      rw [List.count_filter (by simp [hn])]
      exact hg j (by omega))
    rw [show i+1+d=i+(d+1) by omega] at h
    have := trim (p i) xs
    have := hg i (Nat.le_refl _)
    omega

theorem sweep_ray {s : State} {x y : Int} {n : Nat} {xs : List Point} {b : Bool}
    (h : ∀ z : Int, Side b x z → leak s (z,y) n ≤ xs.count (z,y)) :
    traffic s x y 0 n ≤ xs.length := by
  obtain ⟨D,hD⟩ := silent_outside s y 0 n
  let d := D + x.natAbs + 1
  let f := fun i => traffic s (edge b x i) y 0 n
  have hp (a c : Nat) (he : site b x y a = site b x y c) : a = c := by
    cases b <;> simp [site] at he <;> omega
  have hh (i : Nat) (_ : 0 ≤ i) : f i ≤ f (i+1) + xs.count (site b x y i) := by
    have hs : Side b x (site b x y i).1 := by cases b <;> simp [Side,site] <;> omega
    have ha := h _ hs
    cases b
    · have he := (current_gap s (x-i) y n).1
      rw [show x-i-1=edge false x (i+1) by simp [edge];omega] at he
      exact Nat.le_trans he (Nat.add_le_add_left ha _)
    · have he := (current_gap s (x+i+1) y n).2
      rw [show x+i+1-1=x+i by omega,
          show x+i+1=edge true x (i+1) by simp [edge];omega] at he
      have hsite : site true x y i = (edge true x (i+1),y) := by
        simp [site,edge];omega
      rw [hsite] at ha ⊢
      exact Nat.le_trans he (Nat.add_le_add_left ha _)
  have hz : f (0+d) = 0 := hD _ (by unfold d edge;split <;> omega)
  have hw := sweep f (site b x y) hp d 0 xs hh
  rw [hz,Nat.zero_add] at hw
  simpa [f,edge] using hw

private theorem split_width (x : Int) (xs : List Point) :
    (xs.filter (fun p => decide (x < p.1))).length +
    (xs.filter (fun p => decide (p.1 ≤ x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    by_cases h : x < p.1
    · simp [h,Int.not_le.mpr h];omega
    · simp [h,Int.le_of_not_gt h];omega

theorem sweep_row {s : State} (x y : Int) {n : Nat} {xs : List Point}
    (h : ∀ z : Int, leak s (z,y) n ≤ xs.count (z,y)) :
    2 * traffic s x y 0 n ≤ xs.length := by
  have he : traffic s x y 0 n ≤ (xs.filter (fun p => decide (x < p.1))).length := by
    apply sweep_ray (b := true)
    intro z hz
    rw [List.count_filter (a := (z,y)) (p := fun p => decide (x < p.1))
      (decide_eq_true (show x < z from hz))]
    exact h _
  have hw : traffic s x y 0 n ≤ (xs.filter (fun p => decide (p.1 ≤ x))).length := by
    apply sweep_ray (b := false)
    intro z hz
    rw [List.count_filter (a := (z,y)) (p := fun p => decide (p.1 ≤ x))
      (decide_eq_true (show z ≤ x from hz))]
    exact h _
  have := split_width x xs
  omega

/-- Every window, with no ceiling assumption. The list on the right
contains only visits in the immediately higher row at times 0 through
n. The bound charges two endpoint incidences at the initial head and
one at the final head. -/
theorem leaking_hamming {s : State} (x y : Int) {n : Nat} {xs : List Point}
    (hx : ∀ p : Point, p.2 = y → s.board p ≠ (run s n).board p → p ∈ xs) :
    2 * traffic s x y 0 n ≤ xs.length + 2 * (upperTimes s y (n+1)).length + 3 := by
  let us := upperSites s y (n+1)
  let zs := s.pos :: s.pos :: (run s n).pos :: (xs ++ us ++ us)
  have h (z : Int) : leak s (z,y) n ≤ zs.count (z,y) := by
    have hc : changed s (run s n) (z,y) ≤ xs.count (z,y) := by
      unfold changed
      split
      · omega
      · rename_i h
        exact List.count_pos_iff.mpr (hx _ rfl h)
    have hd : us.count (z,y) = (visitTimes s (move (z,y) .north) (n+1)).length :=
      upper_count s z y _
    simp only [zs,List.count_cons,List.count_append,beq_iff_eq,leak,tick]
    omega
  have he := sweep_row x y h
  have := upper_length s y (n+1)
  simp only [zs,List.length_cons,List.length_append,us] at he
  omega

end LangtonsAnt.Returns
