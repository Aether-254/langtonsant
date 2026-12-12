import DiagonalColumnPeriodBound

/-!
# Two-wall column visit bound

The available depth estimate applies from either wall, since a half-turn
preserves Langton's ant. Each cell can be charged to the closer wall and
the resulting bounds can be summed over a column.
-/

namespace LangtonsAnt.DiagonalStrip

theorem visitTimes_half_turn (s : State) (p : Point) (n : Nat) :
    visitTimes (rotateState .south s) (rotatePoint .south p) n = visitTimes s p n := by
  unfold visitTimes
  congr 1
  funext t
  rw [rotate_run]
  simp [rotateState, rotatePoint, Prod.ext_iff]

theorem visit_bound_lower (s : State) (B : Int)
    (hs : ∀ t, B ≤ weight (run s t).pos) (d : Nat) (p : Point)
    (hp : weight p = B+d) (n : Nat) :
    (visitTimes s p n).length ≤ depthVisitBound d := by
  rw [← visitTimes_half_turn]
  apply visit_bound_upper (H := -B)
  · intro t
    rw [rotate_run]
    change -(run s t).pos.1 + -(run s t).pos.2 ≤ -B
    have h := hs t
    unfold weight at h
    omega
  · change -p.1 + -p.2 = -B - (d : Int)
    unfold weight at hp
    omega

/-- Sum of the closer-wall estimates over one column. -/
def twoWallColumnVisitBound (W : Nat) : Nat :=
  ((List.range (W+1)).map (fun j => depthVisitBound (min j (W-j)))).sum

private theorem length_flatMap_le_sum {α β : Type} (xs : List α) (f : α → List β)
    (g : α → Nat) (hg : ∀ x ∈ xs, (f x).length ≤ g x) :
    (xs.flatMap f).length ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hg₁ := hg a (by simp)
    have hg₂ := ih (fun x hx => hg x (by simp [hx]))
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    omega

theorem columnTimes_length_le_two_walls (s : State) (B : Int) (W : Nat)
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (x : Int) (n : Nat) :
    (columnTimes s x n).length ≤ twoWallColumnVisitBound W := by
  let p := fun j : Nat => (x,B+(j:Int)-x)
  let f := fun j : Nat => visitTimes s (p j) n
  let ys := (List.range (W+1)).flatMap f
  have hin : columnTimes s x n ⊆ ys := by
    intro t ht
    obtain ⟨hlt,hx⟩ := mem_columnTimes.mp ht
    obtain ⟨j,hj,hJ⟩ := List.mem_map.mp ((sectionCells_mem_iff
      (W := W) (B := B)).mpr ⟨hx,hs t⟩)
    exact List.mem_flatMap.mpr ⟨j,hj,mem_visitTimes.mpr ⟨hlt,hJ.symm⟩⟩
  have hnodup : (columnTimes s x n).Nodup := List.filter_sublist.nodup List.nodup_range
  refine Nat.le_trans (hnodup.length_le_of_subset hin) ?_
  apply length_flatMap_le_sum
  intro j hj
  have hlt : j < W+1 := List.mem_range.mp hj
  have hp : weight (p j) = B + (j:Int) := by simp only [p, weight]; omega
  by_cases he : j ≤ W-j
  · rw [Nat.min_eq_left he]
    exact visit_bound_lower s B (fun t => (hs t).1) j (p j) hp n
  · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge he))]
    exact visit_bound_upper s (B+W) (fun t => (hs t).2) (W-j) (p j) (by omega) n

theorem eastEntryTimes_length_le_two_walls (s : State) (B : Int) (W : Nat)
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (cut : Int) (n : Nat) :
    (eastEntryTimes s cut n).length ≤ twoWallColumnVisitBound W := by
  have hn : (eastEntryTimes s cut n).Nodup := List.filter_sublist.nodup List.nodup_range
  apply Nat.le_trans (hn.length_le_of_subset (l₂ := columnTimes s cut n) ?_)
    (columnTimes_length_le_two_walls s B W hs cut n)
  intro t ht
  obtain ⟨ht,he⟩ := mem_eastEntryTimes.mp ht
  exact mem_columnTimes.mpr ⟨ht,(eastEntry_positions he).1⟩

theorem highway_period_le_of_two_walls {s : State} {P T : Nat} {m : Int}
    (B : Int) (W : Nat) (hm : 0 < m) (h : HighwayFrom s T P (m,-m))
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W) :
    P ≤ m.toNat * twoWallColumnVisitBound W :=
  period_le_of_column_visits hm (columnTimes_length_le_two_walls s B W hs)
    (fun t ht => congrArg Prod.fst (h t ht).1)

theorem highway_period_le_of_tail_two_walls {s : State} {P T : Nat} {m : Int}
    (B : Int) (W S : Nat) (hm : 0 < m) (h : HighwayFrom s T P (m,-m))
    (hs : ∀ t, S ≤ t → B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W) :
    P ≤ m.toNat * twoWallColumnVisitBound W := by
  have hh : HighwayFrom (run s (S+T)) 0 P (m,-m) := by
    intro t _
    simpa only [← run_add, Nat.add_assoc] using h (S+T+t) (by omega)
  exact highway_period_le_of_two_walls B W hm hh (fun t => by
    rw [← run_add]
    exact hs (S+T+t) (by omega))

theorem twoWallColumnVisitBound_ten : twoWallColumnVisitBound 10 = 6813 := by
  decide +kernel


/-- The contribution to a column from the selected parity of levels. -/
def parityColumnVisitBound (W e : Nat) : Nat :=
  ((List.range (W+1)).map (fun j =>
    if j%2=e then depthVisitBound (min j (W-j)) else 0)).sum

def parityColumnTimes (s : State) (B x : Int) (e n : Nat) : List Nat :=
  (columnTimes s x n).filter
    (fun t => decide ((weight (run s t).pos - B)%2 = (e : Int)))

theorem mem_parityColumnTimes {s : State} {B x : Int} {e n t : Nat} :
    t ∈ parityColumnTimes s B x e n ↔ t < n ∧ (run s t).pos.1 = x ∧
      (weight (run s t).pos - B)%2 = e := by
  simp [parityColumnTimes, and_assoc]

theorem parityColumnTimes_length_le (s : State) (B : Int) (W : Nat)
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (x : Int) (e n : Nat) :
    (parityColumnTimes s B x e n).length ≤ parityColumnVisitBound W e := by
  let p := fun j : Nat => (x,B+(j:Int)-x)
  let f := fun j : Nat => if j%2=e then visitTimes s (p j) n else []
  let ys := (List.range (W+1)).flatMap f
  have hin : parityColumnTimes s B x e n ⊆ ys := by
    intro t ht
    obtain ⟨hlt,hx,he⟩ := mem_parityColumnTimes.mp ht
    obtain ⟨j,hj,hJ⟩ := List.mem_map.mp ((sectionCells_mem_iff
      (W := W) (B := B)).mpr ⟨hx,hs t⟩)
    have hp : weight (p j) = B + (j:Int) := by simp only [p, weight]; omega
    change p j = (run s t).pos at hJ
    rw [← hJ, hp] at he
    have hjpar : j%2=e := by omega
    apply List.mem_flatMap.mpr
    exact ⟨j,hj,by simpa only [f, hjpar, ↓reduceIte] using
      (mem_visitTimes.mpr ⟨hlt,hJ.symm⟩)⟩
  have hnodup : (parityColumnTimes s B x e n).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup List.nodup_range)
  refine Nat.le_trans (hnodup.length_le_of_subset hin) ?_
  apply length_flatMap_le_sum
  intro j hj
  have hlt : j < W+1 := List.mem_range.mp hj
  have hp : weight (p j) = B + (j:Int) := by simp only [p, weight]; omega
  by_cases hjp : j%2=e
  · simp only [f, hjp, ↓reduceIte]
    by_cases he : j ≤ W-j
    · rw [Nat.min_eq_left he]
      exact visit_bound_lower s B (fun t => (hs t).1) j (p j) hp n
    · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge he))]
      exact visit_bound_upper s (B+W) (fun t => (hs t).2) (W-j) (p j) (by omega) n
  · simp [f, hjp]

/-- Each east crossing uses the fixed vertical-arrival parity on its
source column, and the other parity on its target column. -/
theorem eastEntry_parities {s : State} {cut B : Int} {t : Nat}
    (h : EastEntry s cut t) :
    (weight (run s t).pos - B)%2 = (axisParity s - B)%2 ∧
      (weight (run s (t+1)).pos - B)%2 = 1 - (axisParity s - B)%2 := by
  have hd := (eastEntry_positions h).2.2
  have hw : weight (run s (t+1)).pos = weight (run s t).pos + 1 := by
    have hp : (run s (t+1)).pos = move (run s t).pos (run s (t+1)).dir := rfl
    rw [hp, hd]
    simp only [weight, move]
    omega
  have ha := axisParity_run s (t+1)
  rw [show axisParity (run s (t+1)) = (weight (run s (t+1)).pos + 1)%2 by
    simp only [axisParity, hd, Direction.horizontal, ↓reduceIte], hw] at ha
  omega

/-- Bounding by the smaller of the two parity budgets gives a uniform
edge-crossing bound, without assuming any particular pose parity. -/
def twoWallEntryBound (W : Nat) : Nat :=
  min (parityColumnVisitBound W 0) (parityColumnVisitBound W 1)

theorem eastEntryTimes_length_le_smaller_parity (s : State) (B : Int) (W : Nat)
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (cut : Int) (n : Nat) :
    (eastEntryTimes s cut n).length ≤ twoWallEntryBound W := by
  let r := ((axisParity s-B)%2).toNat
  have hr : (r:Int) = (axisParity s-B)%2 := Int.toNat_of_nonneg (by omega)
  have hr' : ((1-r : Nat) : Int) = 1-(axisParity s-B)%2 := by omega
  have hn : (eastEntryTimes s cut n).Nodup := List.filter_sublist.nodup List.nodup_range
  have hsource : (eastEntryTimes s cut n).length ≤ parityColumnVisitBound W r := by
    apply Nat.le_trans (hn.length_le_of_subset (l₂ := parityColumnTimes s B cut r n) ?_)
      (parityColumnTimes_length_le s B W hs cut r n)
    intro t ht
    obtain ⟨hlt,he⟩ := mem_eastEntryTimes.mp ht
    exact mem_parityColumnTimes.mpr ⟨hlt,(eastEntry_positions he).1,
      (eastEntry_parities he).1.trans hr.symm⟩
  have hdest : (eastEntryTimes s cut n).length ≤ parityColumnVisitBound W (1-r) := by
    let ys := parityColumnTimes s B (cut+1) (1-r) (n+1)
    have hsub : eastEntryTimes s cut n ⊆ ys.map (fun u => u-1) := by
      intro t ht
      obtain ⟨hlt,he⟩ := mem_eastEntryTimes.mp ht
      exact List.mem_map.mpr ⟨t+1, mem_parityColumnTimes.mpr ⟨by omega,
        (eastEntry_positions he).2.1, (eastEntry_parities he).2.trans hr'.symm⟩, by omega⟩
    have hbound := hn.length_le_of_subset hsub
    rw [List.length_map] at hbound
    exact Nat.le_trans hbound (parityColumnTimes_length_le s B W hs (cut+1) (1-r) (n+1))
  rcases (show r=0 ∨ r=1 by omega) with h | h
  · rw [h] at hsource hdest
    exact Nat.le_min.mpr ⟨hsource,hdest⟩
  · rw [h] at hsource hdest
    exact Nat.le_min.mpr ⟨hdest,hsource⟩

theorem twoWallEntryBound_ten : twoWallEntryBound 10 = 2178 := by
  decide +kernel

end LangtonsAnt.DiagonalStrip
