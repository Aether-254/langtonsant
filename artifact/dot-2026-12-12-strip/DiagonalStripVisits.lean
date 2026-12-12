import Symmetry

/-!
# Uniform visit bound in a diagonal strip

A visit to a cell with the wrong color for an upper corner must make an
excursion one level higher, either immediately before or immediately after.
Such charges never collide for a fixed cell: the ant cannot U-turn. The
colors of repeated visits alternate, so the higher visits bound all visits.
This argument does not need finite initial support.
-/

namespace LangtonsAnt.DiagonalStrip

def visitTimes (s : State) (p : Point) (n : Nat) : List Nat :=
  (List.range n).filter fun t => decide ((run s t).pos = p)

def colorTimes (s : State) (p : Point) (c : Bool) (n : Nat) : List Nat :=
  (List.range n).filter fun t => decide ((run s t).pos = p) && ((run s t).board p == c)

@[simp] theorem mem_visitTimes {s : State} {p : Point} {n t : Nat} :
    t ∈ visitTimes s p n ↔ t < n ∧ (run s t).pos = p := by
  simp [visitTimes]

@[simp] theorem mem_colorTimes {s : State} {p : Point} {c : Bool} {n t : Nat} :
    t ∈ colorTimes s p c n ↔ t < n ∧ (run s t).pos = p ∧ (run s t).board p = c := by
  simp [colorTimes]

theorem colorTimes_nodup (s : State) (p : Point) (c : Bool) (n : Nat) :
    (colorTimes s p c n).Nodup :=
  List.filter_sublist.nodup List.nodup_range

theorem visitTimes_nodup (s : State) (p : Point) (n : Nat) :
    (visitTimes s p n).Nodup :=
  List.filter_sublist.nodup List.nodup_range

private theorem visitTimes_succ (s : State) (p : Point) (k : Nat) :
    (visitTimes s p (k+1)).length = (visitTimes s p k).length +
      (if (run s k).pos = p then 1 else 0) := by
  by_cases hp : (run s k).pos = p <;> simp [visitTimes, List.range_succ, hp]

private theorem colorTimes_succ (s : State) (p : Point) (c : Bool) (k : Nat) :
    (colorTimes s p c (k+1)).length = (colorTimes s p c k).length +
      (if (run s k).pos = p ∧ (run s k).board p = c then 1 else 0) := by
  by_cases hp : (run s k).pos = p <;>
    by_cases hc : (run s k).board p = c <;> simp [colorTimes, List.range_succ, hp, hc]

private theorem visit_balance (s : State) (p : Point) (n : Nat) :
    (visitTimes s p n).length =
      (colorTimes s p true n).length + (colorTimes s p false n).length ∧
    (colorTimes s p true n).length + (if (run s n).board p then 1 else 0) =
      (colorTimes s p false n).length + (if s.board p then 1 else 0) := by
  induction n with
  | zero =>
    constructor
    · rfl
    · rfl
  | succ k ih =>
    have he : (run s (k+1)).board p = flip (run s k).board (run s k).pos p := rfl
    rw [he]
    simp only [visitTimes_succ, colorTimes_succ]
    obtain ⟨ih₁,ih₂⟩ := ih
    by_cases hp : (run s k).pos = p
    · cases hc : (run s k).board p <;> cases hs : s.board p <;>
        simp [hp, hc, hs, flip] at ih₂ ⊢ <;> omega
    · have hn : p ≠ (run s k).pos := Ne.symm hp
      simp [hp, flip, hn, ih₁, ih₂]

theorem visits_le_twice_color_add_one (s : State) (p : Point) (c : Bool) (n : Nat) :
    (visitTimes s p n).length ≤ 2 * (colorTimes s p c n).length + 1 := by
  obtain ⟨h₀,h₁⟩ := visit_balance s p n
  cases c <;> cases hc : (run s n).board p <;> cases hs : s.board p <;>
    simp [hc, hs] at h₁ <;> omega

def upperColor (s : State) (p : Point) : Bool :=
  decide (weight p % 2 = axisParity s)

private theorem upperColor_eq {s : State} {p : Point} {t : Nat} (hp : (run s t).pos = p) :
    upperColor s p = !(run s t).dir.horizontal := by
  have h := axisParity_run s t
  unfold upperColor axisParity at h ⊢
  rw [hp] at h
  cases hd : (run s t).dir.horizontal
  · simp [hd] at h ⊢
    exact h
  · simp [hd] at h ⊢
    omega

private theorem higher_neighbor {p q : Point} {d : Direction}
    (hm : move p d = q ∨ move q d = p) (hw : weight p < weight q) :
    q = move p .north ∨ q = move p .east := by
  rcases hm with hm | hm
  · subst q
    cases d <;> simp [move, weight] at hw ⊢ <;> omega
  · obtain ⟨x,y⟩ := p
    obtain ⟨u,v⟩ := q
    cases d <;> simp [move, weight] at hm hw ⊢ <;> omega

private theorem noncorner_raises {s : State} {p : Point} {t : Nat}
    (ht : 0 < t) (hp : (run s t).pos = p) (hb : (run s t).board p = !upperColor s p) :
    weight p < weight (run s (t-1)).pos ∨ weight p < weight (run s (t+1)).pos := by
  cases t with
  | zero => omega
  | succ k =>
    apply Classical.byContradiction
    intro hn
    have h₁ : weight (run s k).pos ≤ weight p := by
      simp only [Nat.add_sub_cancel] at hn
      omega
    have h₂ : weight (run s (k+1+1)).pos ≤ weight p := by omega
    have hm : move (run s k).pos (run s (k+1)).dir = p := hp
    have hnext : (run s (k+1+1)).pos =
        move p (turn ((run s (k+1)).board p) (run s (k+1)).dir) := by
      change move (run s (k+1)).pos
        (turn ((run s (k+1)).board (run s (k+1)).pos) (run s (k+1)).dir) = _
      rw [hp]
    rw [hnext] at h₂
    have hc := corner_color hm h₁ h₂
    rw [← upperColor_eq hp, hb] at hc
    cases upperColor s p <;> simp_all

private theorem no_return_two (s : State) (t : Nat) :
    (run s (t+2)).pos ≠ (run s t).pos := by
  have h (p : Point) (d : Direction) (c : Bool) :
      move (move p d) (turn c d) ≠ p := by
    obtain ⟨x,y⟩ := p
    cases d <;> cases c <;> simp [move, turn, Direction.left, Direction.right] <;> omega
  exact h _ _ _

private def charge (s : State) (p : Point) (t : Nat) : Option Nat :=
  if t = 0 then none else
    some (if weight p < weight (run s (t-1)).pos then t-1 else t+1)

private theorem charge_inj {s : State} {p : Point} {t u : Nat}
    (ht : (run s t).pos = p) (hu : (run s u).pos = p)
    (he : charge s p t = charge s p u) : t = u := by
  by_cases h₀ : t = 0 <;> by_cases h₁ : u = 0
  · omega
  · simp [charge, h₀, h₁] at he
  · simp [charge, h₀, h₁] at he
  · simp only [charge, h₀, h₁, ↓reduceIte, Option.some.injEq] at he
    split at he <;> split at he <;> try omega
    · have hu' : u + 2 = t := by omega
      exact (no_return_two s u ((congrArg (fun k => (run s k).pos) hu').trans (ht.trans hu.symm))).elim
    · have ht' : t + 2 = u := by omega
      exact (no_return_two s t ((congrArg (fun k => (run s k).pos) ht').trans (hu.trans ht.symm))).elim

private theorem nodup_map_of_local_inj {α β : Type} (f : α → β) {xs : List α}
    (hn : xs.Nodup) (hi : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hn.2 (fun x hx y hy => hi x (by simp [hx]) y (by simp [hy])),⟩
    intro hh
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hh
    have hba := hi b (by simp [hb]) a (by simp) he
    exact hn.1 (hba ▸ hb)

theorem bad_visits_charge (s : State) (p : Point) (n : Nat) :
    (colorTimes s p (!upperColor s p) n).length ≤
      1 + (visitTimes s (move p .north) (n+1)).length +
          (visitTimes s (move p .east) (n+1)).length := by
  let xs := colorTimes s p (!upperColor s p) n
  let ys := none :: ((visitTimes s (move p .north) (n+1) ++
    visitTimes s (move p .east) (n+1)).map some)
  have hn : (xs.map (charge s p)).Nodup :=
    nodup_map_of_local_inj _ (colorTimes_nodup ..) (fun _ ha _ hb =>
      charge_inj (mem_colorTimes.mp ha).2.1 (mem_colorTimes.mp hb).2.1)
  have hs : xs.map (charge s p) ⊆ ys := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hn,hp,hb⟩ := mem_colorTimes.mp ht
    by_cases hz : t = 0
    · simp [ys, charge, hz]
    · have hne := noncorner_raises (by omega) hp hb
      have hprev : move (run s (t-1)).pos (run s t).dir = p := by
        have he : t - 1 + 1 = t := by omega
        have hmove : move (run s (t-1)).pos (run s (t-1+1)).dir = (run s (t-1+1)).pos := rfl
        rw [he, hp] at hmove
        exact hmove
      have hnext : move p (run s (t+1)).dir = (run s (t+1)).pos := by
        rw [← hp]
        rfl
      by_cases hh : weight p < weight (run s (t-1)).pos
      · have he := higher_neighbor (Or.inr hprev) hh
        simpa [ys, charge, hz, hh, show t-1<n+1 by omega] using he
      · have he := higher_neighbor (Or.inl hnext) (hne.resolve_left hh)
        simpa [ys, charge, hz, hh, show t+1<n+1 by omega] using he
  have he := hn.length_le_of_subset hs
  simp only [xs, ys, List.length_map, List.length_cons, List.length_append] at he
  omega

/-- Uniform count bound for a cell at depth d below a global upper diagonal. -/
def depthVisitBound : Nat → Nat
  | 0 => 3
  | d + 1 => 4 * depthVisitBound d + 3

theorem visit_bound_upper (s : State) (H : Int)
    (hH : ∀ n, weight (run s n).pos ≤ H) (d : Nat) (p : Point)
    (hp : weight p = H - d) (n : Nat) :
    (visitTimes s p n).length ≤ depthVisitBound d := by
  induction d generalizing p n with
  | zero =>
    have ha : visitTimes s (move p .north) (n+1) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t ht
      have he := hH t
      rw [(mem_visitTimes.mp ht).2] at he
      simp [move, weight] at hp he
      omega
    have hb : visitTimes s (move p .east) (n+1) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t ht
      have he := hH t
      rw [(mem_visitTimes.mp ht).2] at he
      simp [move, weight] at hp he
      omega
    have hc := bad_visits_charge s p n
    have hv := visits_le_twice_color_add_one s p (!upperColor s p) n
    simp [ha,hb] at hc
    unfold depthVisitBound
    omega
  | succ d ih =>
    have ha : weight (move p .north) = H-d := by
      simp [move, weight] at hp ⊢
      omega
    have hb : weight (move p .east) = H-d := by
      simp [move, weight] at hp ⊢
      omega
    have hA := ih (move p .north) ha (n+1)
    have hB := ih (move p .east) hb (n+1)
    have hc := bad_visits_charge s p n
    have hv := visits_le_twice_color_add_one s p (!upperColor s p) n
    unfold depthVisitBound
    omega

private theorem depthVisitBound_mono {a b : Nat} (h : a ≤ b) :
    depthVisitBound a ≤ depthVisitBound b := by
  obtain ⟨k,rfl⟩ := Nat.le.dest h
  induction k with
  | zero => simp
  | succ k ih =>
    change depthVisitBound a ≤ 4 * depthVisitBound (a+k) + 3
    omega

/-- All cells in one column of a strip of span W. -/
def sectionCells (B : Int) (W : Nat) (x : Int) : List Point :=
  (List.range (W+1)).map fun (j : Nat) => (x, B + (j:Int) - x)

theorem sectionCells_mem_iff {B x : Int} {W : Nat} {p : Point} :
    p ∈ sectionCells B W x ↔ p.1 = x ∧ B ≤ weight p ∧ weight p ≤ B+W := by
  unfold sectionCells
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have hh := List.mem_range.mp hj
    refine ⟨rfl,?_,?_⟩ <;> simp only [weight] <;> omega
  · rintro ⟨hx,hlo,hhi⟩
    apply List.mem_map.mpr
    refine ⟨(weight p-B).toNat, List.mem_range.mpr (by omega), ?_⟩
    apply Prod.ext
    · exact hx.symm
    · unfold weight at hlo hhi ⊢
      change B + ((p.1 + p.2 - B).toNat : Int) - x = p.2
      omega

private theorem flatMap_length_le {α β : Type} (f : α → List β) (cells : List α) (K : Nat)
    (h : ∀ a ∈ cells, (f a).length ≤ K) :
    (cells.flatMap f).length ≤ cells.length * K := by
  induction cells with
  | nil => simp
  | cons a cells ih =>
    have ha := h a (by simp)
    have hs := ih (fun b hb => h b (by simp [hb]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

def columnTimes (s : State) (x : Int) (n : Nat) : List Nat :=
  (List.range n).filter fun t => decide ((run s t).pos.1 = x)

@[simp] theorem mem_columnTimes {s : State} {x : Int} {n t : Nat} :
    t ∈ columnTimes s x n ↔ t < n ∧ (run s t).pos.1 = x := by
  simp [columnTimes]

def columnVisitBound (W : Nat) : Nat := (W+1) * depthVisitBound W

theorem columnTimes_length_le (s : State) (B : Int) (W : Nat)
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (x : Int) (n : Nat) :
    (columnTimes s x n).length ≤ columnVisitBound W := by
  let cells := sectionCells B W x
  have hsub : columnTimes s x n ⊆ cells.flatMap (fun p => visitTimes s p n) := by
    intro t ht
    obtain ⟨hn,hx⟩ := mem_columnTimes.mp ht
    exact List.mem_flatMap.mpr ⟨(run s t).pos, sectionCells_mem_iff.mpr ⟨hx,hs t⟩,
      mem_visitTimes.mpr ⟨hn,rfl⟩⟩
  have hn : (columnTimes s x n).Nodup := List.filter_sublist.nodup List.nodup_range
  apply Nat.le_trans (hn.length_le_of_subset hsub)
  have hc : cells.length = W+1 := by simp [cells,sectionCells]
  have h := flatMap_length_le (fun p => visitTimes s p n) cells (depthVisitBound W) (by
    intro p hp
    obtain ⟨_,hl,hh⟩ := sectionCells_mem_iff.mp hp
    let d := (B+(W:Int)-weight p).toNat
    have hd : (d:Int) = B+W-weight p := by unfold d; omega
    exact Nat.le_trans (visit_bound_upper s (B+W) (fun t => (hs t).2) d p (by omega) n)
      (depthVisitBound_mono (by omega)))
  simpa only [hc,columnVisitBound] using h

theorem x_step_bounds (s : State) (t : Nat) :
    (run s t).pos.1 - 1 ≤ (run s (t+1)).pos.1 ∧
    (run s (t+1)).pos.1 ≤ (run s t).pos.1 + 1 := by
  have hm : (run s (t+1)).pos = move (run s t).pos (run s (t+1)).dir := rfl
  rw [hm]
  cases (run s (t+1)).dir <;> simp [move] <;> omega

/-- Time t denotes the step from t to t+1, which ends on the east side. -/
def EastEntry (s : State) (cut : Int) (t : Nat) : Prop :=
  (run s t).pos.1 ≤ cut ∧ cut < (run s (t+1)).pos.1

instance (s : State) (cut : Int) (t : Nat) : Decidable (EastEntry s cut t) := by
  unfold EastEntry
  infer_instance

theorem eastEntry_positions {s : State} {cut : Int} {t : Nat} (h : EastEntry s cut t) :
    (run s t).pos.1 = cut ∧ (run s (t+1)).pos.1 = cut+1 ∧
      (run s (t+1)).dir = .east := by
  have hb := x_step_bounds s t
  obtain ⟨hlo,hhi⟩ := h
  have h₁ : (run s t).pos.1 = cut := by omega
  have h₂ : (run s (t+1)).pos.1 = cut+1 := by omega
  refine ⟨h₁,h₂,?_⟩
  have hm : (run s (t+1)).pos = move (run s t).pos (run s (t+1)).dir := rfl
  rw [hm] at h₂
  cases hd : (run s (t+1)).dir
  · rw [hd] at h₂
    have hh : (run s t).pos.1 = cut+1 := h₂
    omega
  · rfl
  · rw [hd] at h₂
    have hh : (run s t).pos.1 = cut+1 := h₂
    omega
  · rw [hd] at h₂
    have hh : (run s t).pos.1 - 1 = cut+1 := h₂
    omega

def eastEntryTimes (s : State) (cut : Int) (n : Nat) : List Nat :=
  (List.range n).filter fun t => decide (EastEntry s cut t)

@[simp] theorem mem_eastEntryTimes {s : State} {cut : Int} {t n : Nat} :
    t ∈ eastEntryTimes s cut n ↔ t < n ∧ EastEntry s cut t := by
  simp [eastEntryTimes]

theorem mem_eastEntryTimes_strict {s : State} {X : Int} {t n : Nat} :
    t ∈ eastEntryTimes s (X-1) n ↔
      t < n ∧ (run s t).pos.1 < X ∧ X ≤ (run s (t+1)).pos.1 := by
  rw [mem_eastEntryTimes]
  unfold EastEntry
  omega

theorem eastEntryTimes_sorted (s : State) (cut : Int) (n : Nat) :
    (eastEntryTimes s cut n).Pairwise (· < ·) :=
  List.pairwise_lt_range.sublist List.filter_sublist

theorem eastEntryTimes_length_le (s : State) (B : Int) (W : Nat)
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (cut : Int) (n : Nat) :
    (eastEntryTimes s cut n).length ≤ columnVisitBound W := by
  have hn : (eastEntryTimes s cut n).Nodup := List.filter_sublist.nodup List.nodup_range
  apply Nat.le_trans (hn.length_le_of_subset (l₂ := columnTimes s cut n) ?_)
    (columnTimes_length_le s B W hs cut n)
  intro t ht
  obtain ⟨ht,he⟩ := mem_eastEntryTimes.mp ht
  exact mem_columnTimes.mpr ⟨ht,(eastEntry_positions he).1⟩

/-- A predicate with a uniform prefix-count bound is eventually always false. -/
theorem eventually_false_of_count_bound (f : Nat → Bool) (K : Nat)
    (hf : ∀ n, ((List.range n).filter f).length ≤ K) :
    ∃ N, ∀ t, N ≤ t → f t = false := by
  let count := fun n => ((List.range n).filter f).length
  have hmono {n m} (h : n ≤ m) : count n ≤ count m :=
    ((List.range_sublist.mpr h).filter f).length_le
  have hmax (c : Nat → Nat) (K : Nat) (hc : ∀ n, c n ≤ K) :
      ∃ N, ∀ n, c n ≤ c N := by
    induction K with
    | zero => exact ⟨0,fun n => by have := hc n; omega⟩
    | succ K ih =>
      by_cases he : ∃ N, c N = K+1
      · obtain ⟨N,hN⟩ := he
        exact ⟨N,fun n => by have := hc n; omega⟩
      · apply ih
        intro n
        have hb := hc n
        have hn : c n ≠ K+1 := fun h => he ⟨n,h⟩
        omega
  obtain ⟨N,hN⟩ := hmax count K hf
  refine ⟨N,?_⟩
  intro t ht
  have h₁ := hN (t+1)
  have h₂ := hmono ht
  cases h : f t
  · rfl
  · have he : count (t+1) = count t + 1 := by simp [count,List.range_succ,h]
    omega

/-- The finite list records every east entry, sorted by occurrence time. -/
theorem complete_east_entry_list (s : State) (B : Int) (W : Nat)
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (cut : Int) :
    ∃ ts : List Nat, ts.length ≤ columnVisitBound W ∧ ts.Pairwise (· < ·) ∧
      ∀ t, t ∈ ts ↔ EastEntry s cut t := by
  obtain ⟨N,hN⟩ := eventually_false_of_count_bound
    (fun t => decide (EastEntry s cut t)) (columnVisitBound W)
    (eastEntryTimes_length_le s B W hs cut)
  refine ⟨eastEntryTimes s cut N, eastEntryTimes_length_le s B W hs cut N,
    eastEntryTimes_sorted s cut N, ?_⟩
  intro t
  rw [mem_eastEntryTimes]
  refine ⟨And.right,fun ht => ⟨?_,ht⟩⟩
  by_cases hn : t < N
  · exact hn
  · have hh := hN t (by omega)
    simp [ht] at hh

/-- Each fixed column is permanently vacated. -/
theorem column_eventually_avoided (s : State) (B : Int) (W : Nat)
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (x : Int) : ∃ N, ∀ t, N ≤ t → (run s t).pos.1 ≠ x := by
  obtain ⟨N,hN⟩ := eventually_false_of_count_bound
    (fun t => decide ((run s t).pos.1 = x)) (columnVisitBound W)
    (columnTimes_length_le s B W hs x)
  exact ⟨N,fun t ht => of_decide_eq_false (hN t ht)⟩

/-- A permanently vacated column has a well-defined eventual side. -/
theorem column_eventual_side (s : State) (x : Int)
    (h : ∃ N, ∀ t, N ≤ t → (run s t).pos.1 ≠ x) :
    (∃ N, ∀ t, N ≤ t → (run s t).pos.1 < x) ∨
      (∃ N, ∀ t, N ≤ t → x < (run s t).pos.1) := by
  obtain ⟨N,hN⟩ := h
  by_cases hstart : (run s N).pos.1 < x
  · left
    refine ⟨N,?_⟩
    intro t ht
    obtain ⟨k,rfl⟩ := Nat.le.dest ht
    induction k with
    | zero => simpa using hstart
    | succ k ih =>
      have hb := (x_step_bounds s (N+k)).2
      have hn := hN (N+k+1) (by omega)
      change (run s (N+k+1)).pos.1 < x
      omega
  · right
    refine ⟨N,?_⟩
    intro t ht
    obtain ⟨k,rfl⟩ := Nat.le.dest ht
    induction k with
    | zero => have hn := hN N (by omega); simp only [Nat.add_zero]; omega
    | succ k ih =>
      have hb := (x_step_bounds s (N+k)).1
      have hn := hN (N+k+1) (by omega)
      change x < (run s (N+k+1)).pos.1
      omega

def EscapesEast (s : State) : Prop :=
  ∀ x : Int, ∃ N, ∀ t, N ≤ t → x < (run s t).pos.1

def EscapesWest (s : State) : Prop :=
  ∀ x : Int, ∃ N, ∀ t, N ≤ t → (run s t).pos.1 < x

private theorem no_permanent_finite_band (s : State) (L U B : Int) (W T : Nat)
    (hs : ∀ t, T ≤ t → B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (hx : ∀ t, T ≤ t → L ≤ (run s t).pos.1 ∧ (run s t).pos.1 ≤ U) : False := by
  let xs := (List.range ((U-L).toNat+1)).map fun j : Nat => L+(j:Int)
  let cells := xs.flatMap (sectionCells B W)
  obtain ⟨t,ht,hn⟩ := escapes_finite_set_after s cells T
  apply hn
  obtain ⟨hlo,hhi⟩ := hx t ht
  refine List.mem_flatMap.mpr ⟨(run s t).pos.1,?_,sectionCells_mem_iff.mpr ⟨rfl,hs t ht⟩⟩
  apply List.mem_map.mpr
  refine ⟨((run s t).pos.1-L).toNat,List.mem_range.mpr (by omega),by omega⟩

/-- Even for infinite initial boards, confinement to a diagonal strip
forces eventual escape through one of its ends. -/
theorem strip_escapes_one_end (s : State) (B : Int) (W : Nat)
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W) :
    EscapesEast s ∨ EscapesWest s := by
  have hside (x : Int) := column_eventual_side s x (column_eventually_avoided s B W hs x)
  rcases hside 0 with ⟨N,hN⟩ | ⟨N,hN⟩
  · right
    intro x
    rcases hside x with h | ⟨M,hM⟩
    · exact h
    · exfalso
      apply no_permanent_finite_band s x 0 B W (N+M) (fun t _ => hs t)
      intro t ht
      exact ⟨Int.le_of_lt (hM t (by omega)), Int.le_of_lt (hN t (by omega))⟩
  · left
    intro x
    rcases hside x with ⟨M,hM⟩ | h
    · exfalso
      apply no_permanent_finite_band s 0 x B W (N+M) (fun t _=> hs t)
      intro t ht
      exact ⟨Int.le_of_lt (hN t (by omega)), Int.le_of_lt (hM t (by omega))⟩
    · exact h

/-- Confinement need only hold after an arbitrary finite transient. -/
theorem strip_tail_escapes_one_end (s : State) (B : Int) (W T : Nat)
    (hs : ∀ t, T ≤ t → B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W) :
    EscapesEast s ∨ EscapesWest s := by
  have h := strip_escapes_one_end (run s T) B W (fun t => by
    rw [← run_add]
    exact hs (T+t) (by omega))
  rcases h with h | h
  · left
    intro x
    obtain ⟨N,hN⟩ := h x
    refine ⟨T+N,fun t ht => ?_⟩
    have hh := hN (t-T) (by omega)
    rw [← run_add, show T+(t-T)=t by omega] at hh
    exact hh
  · right
    intro x
    obtain ⟨N,hN⟩ := h x
    refine ⟨T+N,fun t ht => ?_⟩
    have hh := hN (t-T) (by omega)
    rw [← run_add, show T+(t-T)=t by omega] at hh
    exact hh

/-- A uniform prefix-count bound also excludes recurrence in a half-plane. -/
theorem halfplane_cells_eventually_avoided (s : State) (H : Int)
    (hs : ∀ t, weight (run s t).pos ≤ H) (p : Point) :
    ∃ N, ∀ t, N ≤ t → (run s t).pos ≠ p := by
  by_cases hp : weight p ≤ H
  · let d := (H-weight p).toNat
    have hd : (d:Int) = H-weight p := by unfold d; omega
    obtain ⟨N,hN⟩ := eventually_false_of_count_bound
      (fun t => decide ((run s t).pos = p)) (depthVisitBound d)
      (visit_bound_upper s H hs d p (by omega))
    exact ⟨N,fun t ht => of_decide_eq_false (hN t ht)⟩
  · exact ⟨0,fun t _ he => by have h := hs t; rw [he] at h; omega⟩


#print axioms visit_bound_upper
#print axioms complete_east_entry_list
#print axioms strip_tail_escapes_one_end
#print axioms halfplane_cells_eventually_avoided

end LangtonsAnt.DiagonalStrip
