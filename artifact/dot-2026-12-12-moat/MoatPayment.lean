import MoatBox

/-!
# A paid query near every reached aperture

With an untouched opening, the first arrival on its central face would
have to come from the east. Rotating by 180 degrees shows it would
simultaneously have to come from the west.
-/

namespace LangtonsAnt.AxialTen.Local

variable {B Z : Int} {s : State} {n : Nat}

private theorem from_back (hs : ¬Core Z B s.pos)
    (hc : ∀ i, i<n → ¬Toll Z B s (run s i).pos)
    (hx : (run s n).pos.1=Z) (hy : Inside B (run s n).pos)
    (hf : ∀ i, i<n → (run s i).pos.1=Z → ¬Inside B (run s i).pos) :
    ∃ i, i+1=n ∧ Z<(run s i).pos.1 := by
  apply Classical.byContradiction
  intro hn
  apply not_forward hs hc _ hx hy
  intro i hi
  rw [gate_pos]
  intro he he' hy'
  by_cases h : i+1<n
  · exact hf _ h he' hy'
  · exact hn ⟨i,by omega,he⟩

private theorem inside_rotation (B : Int) (p : Point) :
    Inside (-B-9) (rotatePoint .south p) ↔ Inside B p := by
  unfold Inside
  simp only [rotatePoint]
  omega

private theorem core_rotation (Z B : Int) (p : Point) :
    Core (-Z) (-B-9) (rotatePoint .south p) ↔ Core Z B p := by
  unfold Core
  rw [inside_rotation]
  simp only [rotatePoint]
  unfold Inside
  omega

private theorem toll_rotation (Z B : Int) (s : State) (p : Point) :
    Toll (-Z) (-B-9) (rotateState .south s) (rotatePoint .south p) ↔ Toll Z B s p := by
  unfold Toll
  rw [inside_rotation]
  simp only [rotateState,rotatePoint_inverse]
  simp only [rotatePoint]
  have h₀ : -Z-21≤ -p.1 ↔ p.1≤Z+21 := by omega
  have h₁ : -p.1≤ -Z+21 ↔ Z-21≤p.1 := by omega
  have h₂ : -p.2= -B-9-1 ↔ p.2=B+10 := by omega
  have h₃ : -p.2= -B-9+10 ↔ p.2=B-1 := by omega
  rw [h₀,h₁,h₂,h₃,and_left_comm,or_left_comm]

/-- The payment is strictly earlier than the target query unless the
starting site is already in the 43-by-10 core. The side walls add
exactly one neighboring row on each side. -/
theorem payment (hx : (run s n).pos.1=Z) (hy : Inside B (run s n).pos) :
    Core Z B s.pos ∨ ∃ i, i<n ∧ Toll Z B s (run s i).pos := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ i, i<n ∧ (run s i).pos.1=Z ∧ Inside B (run s i).pos
    · obtain ⟨i,hi,hx',hy'⟩ := h
      rcases ih i hi hx' hy' with hs|⟨j,hj,hp⟩
      · exact Or.inl hs
      · exact Or.inr ⟨j,by omega,hp⟩
    have hf : ∀ i, i<n → (run s i).pos.1=Z → ¬Inside B (run s i).pos :=
      fun i hi he he' => h ⟨i,hi,he,he'⟩
    by_cases hs : Core Z B s.pos
    · exact Or.inl hs
    right
    apply Classical.byContradiction
    intro hn
    have hc : ∀ i, i<n → ¬Toll Z B s (run s i).pos := fun i hi ht => hn ⟨i,hi,ht⟩
    obtain ⟨i,hi,he⟩ := from_back hs hc hx hy hf
    have hs' : ¬Core (-Z) (-B-9) (rotateState .south s).pos :=
      fun h' => hs ((core_rotation _ _ _).mp h')
    have hc' : ∀ i, i<n → ¬Toll (-Z) (-B-9) (rotateState .south s)
        (run (rotateState .south s) i).pos := by
      intro j hj
      rw [rotate_run]
      exact fun ht => hc j hj ((toll_rotation _ _ _ _).mp ht)
    have hx' : (run (rotateState .south s) n).pos.1= -Z := by
      rw [rotate_run]
      change -(run s n).pos.1= -Z
      omega
    have hy' : Inside (-B-9) (run (rotateState .south s) n).pos := by
      rw [rotate_run]
      exact (inside_rotation _ _).mpr hy
    have hf' : ∀ i, i<n → (run (rotateState .south s) i).pos.1= -Z →
        ¬Inside (-B-9) (run (rotateState .south s) i).pos := by
      intro j hj
      rw [rotate_run]
      intro he' hy''
      change -(run s j).pos.1= -Z at he'
      exact hf j hj (by omega) ((inside_rotation _ _).mp hy'')
    obtain ⟨j,hj,he'⟩ := from_back hs' hc' hx' hy' hf'
    rw [rotate_run,show j=i by omega] at he'
    change -Z< -(run s i).pos.1 at he'
    omega

end LangtonsAnt.AxialTen.Local
