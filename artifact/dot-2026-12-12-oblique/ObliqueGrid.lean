import ObliqueCriterion

/-!
# Bounded chords of a connected lattice path

The coordinate fibres need not be intervals. Connectedness alone
supplies the horizontal edge between any two consecutive occupied
columns. This gives quantitative control of nearly level pairs.
-/

namespace LangtonsAnt.Oblique

def x (s : State) (i : Nat) := (run s i).pos.1
def y (s : State) (i : Nat) := (run s i).pos.2

structure Grid (u v : Nat → Int) (D : Nat) : Prop where
  horizontal : ∀ i, u i - 1 ≤ u (i+1) ∧ u (i+1) ≤ u i + 1
  vertical : ∀ i, v i - 1 ≤ v (i+1) ∧ v (i+1) ≤ v i + 1
  axis : ∀ i, u i = u (i+1) ∨ v i = v (i+1)
  column : ∀ i j, u i = u j → v j ≤ v i + D
  row : ∀ i j, v i = v j → u j ≤ u i + D

def Chords (s : State) (D : Nat) :=
  (∀ i j, x s i = x s j → y s j ≤ y s i + D) ∧
  (∀ i j, y s i = y s j → x s j ≤ x s i + D)

variable {u v : Nat → Int} {D i j : Nat} {s : State}

theorem Chords.grid (h : Chords s D) : Grid (x s) (y s) D := by
  refine ⟨DiagonalStrip.x_step_bounds s,?_,?_,h.1,h.2⟩
  · intro i
    have hm : (run s (i+1)).pos = move (run s i).pos (run s (i+1)).dir := rfl
    unfold y
    rw [hm]
    cases (run s (i+1)).dir <;> simp [move] <;> omega
  · intro i
    have hm : (run s (i+1)).pos = move (run s i).pos (run s (i+1)).dir := rfl
    unfold x y
    rw [hm]
    cases (run s (i+1)).dir <;> simp [move]

theorem Grid.swap (h : Grid u v D) : Grid v u D :=
  ⟨h.vertical,h.horizontal,fun i => (h.axis i).symm,h.row,h.column⟩

theorem Grid.negate (h : Grid u v D) : Grid u (fun i => -v i) D := by
  refine ⟨h.horizontal,?_,?_,?_,?_⟩
  · intro i; have := h.vertical i; omega
  · intro i; have := h.axis i; omega
  · intro i j he; have := h.column j i he.symm; omega
  · intro i j he; exact h.row i j (by omega)

/-- A strict cut with occupied sites on both sides contains an edge
of the path. Its orientation in time is irrelevant. -/
theorem Grid.edge (h : Grid u v D) (L : Int) (hi : u i ≤ L) (hj : L < u j) :
    ∃ a b, u a = L ∧ u b = L+1 ∧ v a = v b := by
  apply Classical.byContradiction
  intro hn
  have side (t : Nat) : u t ≤ L ↔ u (t+1) ≤ L := by
    have hb := h.horizontal t
    have ha := h.axis t
    constructor
    · intro hlo
      by_cases hx : u (t+1) ≤ L
      · exact hx
      · exact (hn ⟨t,t+1,by omega,by omega,by omega⟩).elim
    · intro hlo
      by_cases hx : u t ≤ L
      · exact hx
      · exact (hn ⟨t+1,t,by omega,by omega,by omega⟩).elim
  have all (t : Nat) : u t ≤ L ↔ u 0 ≤ L := by
    induction t with
    | zero => exact Iff.rfl
    | succ t ih => exact (side t).symm.trans ih
  have := (all j).mpr ((all i).mp hi)
  omega

def spread (D n : Nat) := D * (n+1)

theorem Grid.spread_bound (h : Grid u v D) (n : Nat) (hi : u i ≤ u j)
    (hj : u j ≤ u i + n) :
    v j ≤ v i + spread D n ∧ v i ≤ v j + spread D n := by
  induction n generalizing j with
  | zero =>
    have he : u i = u j := by omega
    simpa [spread] using And.intro (h.column i j he) (h.column j i he.symm)
  | succ n ih =>
    have hs : spread D (n+1) = spread D n + D := Nat.mul_succ D (n+1)
    rw [hs]
    by_cases hl : u j ≤ u i + n
    · have := ih hi hl
      omega
    obtain ⟨a,b,ha,hb,he⟩ := h.edge (u j - 1) (i := i) (j := j) (by omega) (by omega)
    have h₀ := ih (j := a) (by omega) (by omega)
    have h₁ := h.column b j (by omega)
    have h₂ := h.column j b (by omega)
    omega

theorem Grid.close (h : Grid u v D) (n : Nat) (hi : u i ≤ u j + n)
    (hj : u j ≤ u i + n) : v j ≤ v i + spread D n := by
  rcases Int.le_total (u i) (u j) with he | he
  · exact (h.spread_bound n he hj).1
  · exact (h.spread_bound n he hi).2

def threshold (D : Nat) := spread D D

theorem Grid.gap (h : Grid u v D) (hg : u i + threshold D < u j) :
    v i + D < v j ∨ v j + D < v i := by
  by_cases ha : v i + D < v j
  · exact Or.inl ha
  by_cases hb : v j + D < v i
  · exact Or.inr hb
  have hx := h.swap.close D (i := i) (j := j) (by omega) (by omega)
  unfold threshold at hg
  omega

end LangtonsAnt.Oblique
