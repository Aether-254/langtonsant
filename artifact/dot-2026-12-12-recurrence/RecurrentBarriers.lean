import LangtonsAnt

/-!
# Recurrent cells and transient barriers

Work with the actual infinite run, without assuming finite support, periodicity, or
any bound on displacement.  In particular, "transient" means occupied only
finitely many times, not "never occupied".  The color used at consecutive visits
alternates; arrival is always along one fixed axis.  Hence the recurrent set is
a grid subgraph of minimum degree three.  The complementary two-neighbor
bootstrap rule has rigid global consequences.
-/

namespace LangtonsAnt.Recurrence

/-- This fixed grid point is visited at arbitrarily late times. -/
def Often (s : State) (x y : Int) : Prop :=
  Recurrent (fun n => (run s n).pos) (x,y)

/-- Never visited again after a finite (cell-dependent) time. -/
def Sparse (s : State) (x y : Int) : Prop :=
  ¬ Often s x y

theorem sparse_iff (s : State) (x y : Int) :
    Sparse s x y ↔ ∃ N, ∀ n, N ≤ n → (run s n).pos ≠ (x,y) := by
  simp only [Sparse, Often, Recurrent, Classical.not_forall, not_exists, not_and]

private theorem color_after (s : State) (x y : Int) (h : Often s x y)
    (T : Nat) (c : Bool) :
    ∃ n, T ≤ n ∧ (run s n).pos = (x,y) ∧ (run s n).board (x,y) = c := by
  apply Classical.byContradiction
  intro hn
  apply recurrent_not_fixed_color s (x,y) h T (!c)
  intro n ht hp
  cases c <;> cases hc : (run s n).board (x,y) <;> first
    | rfl
    | exact (hn ⟨n, ht, hp, hc⟩).elim

private def nbrs (x y : Int) : List Point :=
  [(x-1,y),(x+1,y),(x,y-1),(x,y+1)]

private def before (x y : Int) : Direction → Point
  | .north => (x,y-1)
  | .south => (x,y+1)
  | .east => (x-1,y)
  | .west => (x+1,y)

private theorem move_before {p : Point} {x y : Int} {d : Direction}
    (h : move p d = (x,y)) : p = before x y d := by
  obtain ⟨u,v⟩ := p
  cases d <;> simp [move, before] at * <;> omega

private theorem triple_after (s : State) (x y : Int) (T : Nat)
    (ht : ∀ n, T ≤ n → (run s n).pos ∈ nbrs x y →
      Recurrent (fun i => (run s i).pos) (run s n).pos)
    (h : Often s x y) (c : Bool) :
    ∃ n, (run s n).pos = (x,y) ∧
      Recurrent (fun i => (run s i).pos) (before x y (run s n).dir) ∧
      Recurrent (fun i => (run s i).pos) (move (x,y) (turn c (run s n).dir)) := by
  obtain ⟨n, hn, hp, hc⟩ := color_after s x y h (T+1) c
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨n+1, hp, ?_, ?_⟩
    · have hprev : (run s n).pos = before x y (run s (n+1)).dir :=
        move_before (d := (run s (n+1)).dir) hp
      rw [← hprev]
      apply ht n (by omega)
      rw [hprev]
      cases (run s (n+1)).dir <;> simp [before, nbrs]
    · have hnext : (run s (n+1+1)).pos = move (x,y) (turn c (run s (n+1)).dir) := by
        change move (run s (n+1)).pos
          (turn ((run s (n+1)).board (run s (n+1)).pos) (run s (n+1)).dir) = _
        rw [hp, hc]
      rw [← hnext]
      apply ht (n+1+1) (by omega)
      rw [hnext]
      cases turn c (run s (n+1)).dir <;> simp [move, nbrs]

/-- Every infinitely visited cell has at least three infinitely visited neighbors.
This concerns the orbit itself, not merely the undirected visited-cell graph. -/
theorem three_neighbors {s : State} {x y : Int} (h : Often s x y) :
    (Often s (x-1) y ∧ Often s (x+1) y ∧ Often s x (y-1)) ∨
    (Often s (x-1) y ∧ Often s (x+1) y ∧ Often s x (y+1)) ∨
    (Often s (x-1) y ∧ Often s x (y-1) ∧ Often s x (y+1)) ∨
    (Often s (x+1) y ∧ Often s x (y-1) ∧ Often s x (y+1)) := by
  obtain ⟨T, ht⟩ := recurrent_tail (fun n => (run s n).pos) (nbrs x y)
  obtain ⟨n, hpn, hn, hn'⟩ := triple_after s x y T ht h false
  obtain ⟨m, hpm, hm, hm'⟩ := triple_after s x y T ht h true
  have ha := same_cell_same_axis s (hpn.trans hpm.symm)
  generalize (run s n).dir = d at *
  generalize (run s m).dir = e at *
  cases d <;> cases e <;>
    simp only [Direction.horizontal, turn, Direction.right, Direction.left,
      Bool.false_eq_true, ↓reduceIte, move, before, Often] at ha hn hn' hm hm' ⊢ <;>
    first | contradiction | solve_by_elim (maxDepth := 10) [Or.inl, Or.inr, And.intro]

/-- Unoriented neighboring coordinates on one axis. -/
def Adj (x u : Int) : Prop := u = x-1 ∨ u = x+1

/-- All positions between the endpoints, irrespective of their order. -/
def Between (x y z : Int) : Prop := (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x)

/-- If the neighbor on one given side is absent, all three other
neighbors must be present. The ordered arguments allow transposition. -/
def Guards (P : Int → Int → Prop) : Prop :=
  ∀ x y u, Adj x u → P x y → ¬ P u y →
    P (2*x-u) y ∧ P x (y-1) ∧ P x (y+1)

theorem guards (s : State) : Guards (Often s) := by
  intro x y u hu hp hn
  rcases hu with rfl | rfl
  · rw [show 2*x - (x-1) = x+1 by omega]
    rcases three_neighbors hp with h | h | h | h <;> first | exact (hn h.1).elim | exact h
  · rw [show 2*x - (x+1) = x-1 by omega]
    rcases three_neighbors hp with h | h | h | h <;>
      first | exact (hn h.1).elim | exact (hn h.2.1).elim | exact h

theorem guards_swap (s : State) : Guards (fun y x => Often s x y) := by
  intro y x u hu hp hn
  rcases hu with rfl | rfl
  · rw [show 2*y - (y-1) = y+1 by omega]
    rcases three_neighbors hp with h | h | h | h
    · exact (hn h.2.2).elim
    · exact ⟨h.2.2, h.1, h.2.1⟩
    · exact (hn h.2.1).elim
    · exact (hn h.2.1).elim
  · rw [show 2*y - (y+1) = y-1 by omega]
    rcases three_neighbors hp with h | h | h | h
    · exact ⟨h.2.2, h.1, h.2.1⟩
    · exact (hn h.2.2).elim
    · exact (hn h.2.2).elim
    · exact (hn h.2.2).elim

private theorem walk_interval {Q : Int → Prop} {a b : Int} (ha : Q a)
    (ht : ∀ t, Between a b t → Q t → Q (t-1) ∧ Q (t+1)) :
    Q b := by
  generalize hk : (b-a).natAbs = k
  induction k using Nat.strongRecOn generalizing b with
  | ind k ih =>
    by_cases hab : a = b
    · exact hab ▸ ha
    rcases Int.le_total a b with h | h
    · have hs := ih (b-1-a).natAbs (by omega) (b := b-1)
        (fun t ht' => ht t (by unfold Between at *; omega)) rfl
      have hs' := (ht (b-1) (by unfold Between; omega) hs).2
      rwa [show b-1+1 = b by omega] at hs'
    · have hs := ih (b+1-a).natAbs (by omega) (b := b+1)
        (fun t ht' => ht t (by unfold Between at *; omega)) rfl
      have hs' := (ht (b+1) (by unfold Between; omega) hs).1
      rwa [show b+1-1 = b by omega] at hs'

private theorem adjacent_sparse {P : Int → Int → Prop} (hg : Guards P)
    {x u a b : Int} (hx : Adj x u) (h0 : ¬ P x a)
    (hv : ∀ z, Between a b z → ¬ P u z) : ¬ P x b := by
  intro h
  apply h0
  apply walk_interval (Q := P x) h
  intro t ht hp
  exact (hg x t u hx hp (hv t (by unfold Between at *; omega))).2

/-- A four-connected path made entirely of finitely visited cells. -/
inductive SparsePath (s : State) (a b : Int) : Int → Int → Prop where
  | start : Sparse s a b → SparsePath s a b a b
  | col {x y u} : SparsePath s a b x y → Adj x u → Sparse s u y → SparsePath s a b u y
  | row {x y v} : SparsePath s a b x y → Adj y v → Sparse s x v → SparsePath s a b x v

private theorem extend_box {P : Int → Int → Prop} (hg : Guards P)
    {a b x y u : Int} (hbox : ∀ i j, Between a x i → Between b y j → ¬ P i j)
    (hu : Adj x u) (huy : ¬ P u y) :
    ∀ i j, Between a u i → Between b y j → ¬ P i j := by
  intro i j hi hj
  by_cases h : Between a x i
  · exact hbox i j h hj
  · have e : i = u := by unfold Between Adj at *; omega
    subst i
    apply adjacent_sparse hg (u := x) (by unfold Adj at *; omega) huy
    intro t ht
    apply hbox x t <;> unfold Between at * <;> omega

/-- Any connected transient cluster fills its axis-aligned bounding rectangle.
This includes finite or infinite clusters, with witnesses allowed to depend on
the requested point of the rectangle. -/
theorem sparse_rectangle {s : State} {a b x y : Int} (h : SparsePath s a b x y) :
    ∀ i j, Between a x i → Between b y j → Sparse s i j := by
  induction h with
  | start h =>
    intro i j hi hj
    rw [show i = a by unfold Between at *; omega, show j = b by unfold Between at *; omega]
    exact h
  | col _ hu hs ih =>
    exact extend_box (guards s) ih hu hs
  | row _ hv hs ih =>
    intro i j hi hj
    exact extend_box (guards_swap s) (fun x y hx hy => ih y x hy hx) hv hs j i hj hi

/-- If a connected set of cells with finite individual visit counts spans
both coordinates in both signs, the whole run is pointwise transient. -/
theorem spanning_sparse_path {s : State} {a b : Int}
    (hx : ∀ i, ∃ x y, SparsePath s a b x y ∧ Between a x i)
    (hy : ∀ j, ∃ x y, SparsePath s a b x y ∧ Between b y j) :
    ∀ i j, Sparse s i j := by
  intro i j
  obtain ⟨x,y,h₁,hx'⟩ := hx i
  obtain ⟨u,v,h₂,hy'⟩ := hy j
  have ha : ∀ z, Between a i z → Sparse s z b := by
    intro z hz
    exact sparse_rectangle h₁ z b (by unfold Between at *; omega) (by unfold Between; omega)
  have hb : ∀ z, Between b j z → Sparse s a z := by
    intro z hz
    exact sparse_rectangle h₂ a z (by unfold Between; omega) (by unfold Between at *; omega)
  suffices claim : ∀ z, Between b j z → Sparse s i z from claim j (by unfold Between; omega)
  clear hx' hy' h₁ h₂
  generalize hk : (i-a).natAbs = k
  induction k using Nat.strongRecOn generalizing i with
  | ind k ih =>
    by_cases h : a = i
    · exact h ▸ hb
    let l := if a < i then i-1 else i+1
    have hl : Adj i l ∧ (l-a).natAbs < k ∧ Between a i l := by
      unfold l Adj Between
      split <;> omega
    have H := ih (l-a).natAbs hl.2.1 (i := l)
      (fun t ht => ha t (by unfold Between at *; omega)) rfl
    intro z hz
    apply adjacent_sparse (guards s) hl.1 (ha i (by unfold Between; omega))
    intro t ht
    exact H t (by unfold Between at *; omega)

private theorem occupied_border {P : Int → Int → Prop} (hg : Guards P)
    {a x y : Int} (ha : ∀ t, ¬ P a t) (hp : P x y) :
    ∃ u v, Adj u v ∧ (∀ t, P u t ∧ P v t) ∧ Between a x u := by
  generalize hk : (x-a).natAbs = k
  induction k using Nat.strongRecOn generalizing x y with
  | ind k ih =>
    have h : a ≠ x := fun hax => ha y (hax ▸ hp)
    let l := if a < x then x-1 else x+1
    have hl : Adj x l ∧ (l-a).natAbs < k ∧ Between a x l := by
      unfold l Adj Between
      split <;> omega
    by_cases hq : ∃ t, P l t
    · obtain ⟨t, ht⟩ := hq
      obtain ⟨u,v,hu,hc,hb⟩ := ih (l-a).natAbs hl.2.1 (x := l) (y := t) ht rfl
      exact ⟨u,v,hu,hc,by unfold Between at *; omega⟩
    · have hn : ∀ t, ¬ P l t := fun t ht => hq ⟨t,ht⟩
      refine ⟨x,2*x-l,by unfold Adj at *; omega,?_,by unfold Between; omega⟩
      intro t
      have ht : P x t := walk_interval (Q := P x) hp
        (fun z _ hz => (hg x z l hl.1 hz (hn z)).2)
      exact ⟨ht,(hg x t l hl.1 ht (hn t)).1⟩

/-- In a run with at least one recurrent point, even one entirely transient
column forces a pair of adjacent doubly-infinite recurrent columns. The first
one lies between the transient column and the specified recurrent point. -/
theorem sparse_column_forces_double_column {s : State} {a x y : Int}
    (ha : ∀ t, Sparse s a t) (hp : Often s x y) :
    ∃ u v, Adj u v ∧ (∀ t, Often s u t ∧ Often s v t) ∧ Between a x u :=
  occupied_border (guards s) ha hp

theorem sparse_row_forces_double_row {s : State} {a x y : Int}
    (ha : ∀ t, Sparse s t a) (hp : Often s x y) :
    ∃ u v, Adj u v ∧ (∀ t, Often s t u ∧ Often s t v) ∧ Between a y u :=
  occupied_border (guards_swap s) ha hp

/-- Either the ant eventually leaves each finite set for good, or
the recurrent set projects onto a full axis with a pair of adjacent witnesses
in every fiber. A stronger conclusion holds if either projection is not full. -/
theorem recurrence_projection (s : State) :
    (∀ x y, Sparse s x y) ∨
    (∀ x, ∃ y z, Adj y z ∧ Often s x y ∧ Often s x z) ∨
    (∃ x u, Adj x u ∧ ∀ y, Often s x y ∧ Often s u y) := by
  classical
  by_cases all : ∀ x y, Sparse s x y
  · exact Or.inl all
  simp only [Sparse, Classical.not_forall, Classical.not_not] at all
  obtain ⟨x,y,h⟩ := all
  by_cases complete : ∀ u, ∃ y, Often s u y
  · right; left
    intro u
    obtain ⟨v,hv⟩ := complete u
    rcases three_neighbors hv with H | H | H | H
    · exact ⟨v,v-1,Or.inl rfl,hv,H.2.2⟩
    · exact ⟨v,v+1,Or.inr rfl,hv,H.2.2⟩
    · exact ⟨v,v-1,Or.inl rfl,hv,H.2.1⟩
    · exact ⟨v,v-1,Or.inl rfl,hv,H.2.1⟩
  · right; right
    simp only [Classical.not_forall, not_exists] at complete
    obtain ⟨a,ha⟩ := complete
    obtain ⟨u,v,hu,hpair,_⟩ := sparse_column_forces_double_column ha h
    exact ⟨u,v,hu,hpair⟩

/-- The pointwise transient alternative means eventual exit from every finite
set, with no subsequent return, unlike escape at arbitrarily late times. -/
theorem transient_iff_permanent_escape (s : State) :
    (∀ x y, Sparse s x y) ↔
      ∀ cells : List Point, ∃ T, ∀ n, T ≤ n → (run s n).pos ∉ cells := by
  constructor
  · intro h cells
    obtain ⟨T,ht⟩ := recurrent_tail (fun n => (run s n).pos) cells
    exact ⟨T, fun n hn hp => h _ _ (ht n hn hp)⟩
  · intro h x y
    obtain ⟨T,ht⟩ := h [(x,y)]
    exact (sparse_iff s x y).mpr ⟨T, fun n hn hxy => ht n hn (by simp [hxy])⟩

/-- Sparse crossing test. The row and column need not be avoided uniformly
in time; each individual point only needs its own last-visit bound. -/
theorem sparse_cross_permanent_escape {s : State} {a b : Int}
    (hcol : ∀ y, Sparse s a y) (hrow : ∀ x, Sparse s x b) :
    ∀ cells : List Point, ∃ T, ∀ n, T ≤ n → (run s n).pos ∉ cells := by
  apply (transient_iff_permanent_escape s).mp
  intro x y hp
  obtain ⟨u,v,_,h,_⟩ := sparse_column_forces_double_column hcol hp
  exact hrow u (h b).1

/-- Conversely, pointwise transience can be tested on a single arbitrary
coordinate cross instead of the whole lattice. -/
theorem permanent_escape_iff_sparse_cross (s : State) (a b : Int) :
    (∀ cells : List Point, ∃ T, ∀ n, T ≤ n → (run s n).pos ∉ cells) ↔
      (∀ y, Sparse s a y) ∧ (∀ x, Sparse s x b) := by
  constructor
  · intro h
    have ht := (transient_iff_permanent_escape s).mpr h
    exact ⟨ht a, fun x => ht x b⟩
  · exact fun h => sparse_cross_permanent_escape h.1 h.2

end LangtonsAnt.Recurrence
