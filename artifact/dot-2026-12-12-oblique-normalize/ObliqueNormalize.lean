import ShortDrifts
import AxisTenSpeed
import AxialMinimum148

namespace LangtonsAnt

/-- Shift the phase to change the heading-normalized frame of a
consistent word by any quarter-turn. No reflection is used. -/
theorem ConsistentWord.realize_rotated_drift {P : Nat} {w : Nat→Bool}
    (h : ConsistentWord P w) (r : Direction) :
    ∃ u : Nat→Bool, ConsistentWord P u ∧ wordDrift P u=rotatePoint r (wordDrift P w) := by
  obtain ⟨a,ha,hdir⟩ := UnitDiagonal.ConsistentWord.exists_phase_dir h h.period_pos (inverseRotation r)
  obtain ⟨hc,_,he⟩ := h.growth_shift a
  refine ⟨_,hc,?_⟩
  rw [he,repeatWord_trace w (Nat.le_of_lt ha),hdir]
  cases r <;> rfl

theorem ThreeOneDrift.rotate {v : Point} (h : ThreeOneDrift v) (r : Direction) :
    ThreeOneDrift (rotatePoint r v) := by
  cases r <;> simp [ThreeOneDrift,rotatePoint,and_comm,or_comm] at h ⊢ <;> exact h

theorem ThreeOneDrift.normal_form {v : Point} (h : ThreeOneDrift v) :
    ∃ r z, (z=1 ∨ z=-1) ∧ rotatePoint r v=(3,z) := by
  obtain ⟨x,y⟩ := v
  unfold ThreeOneDrift at h
  rcases h with ⟨hx,hy⟩|⟨hx,hy⟩
  · by_cases hx' : x=3
    · exact ⟨.north,y,by omega,by simp [rotatePoint,hx']⟩
    · have hn : x=-3 := by omega
      exact ⟨.south,-y,by omega,by simp [rotatePoint,hn]⟩
  · by_cases hy' : y=3
    · exact ⟨.east,-x,by omega,by simp [rotatePoint,hy']⟩
    · have hn : y=-3 := by omega
      exact ⟨.west,x,by omega,by simp [rotatePoint,hn]⟩

/-- To exclude all signed/permuted (3,1) tails it suffices to
exclude both oriented words (3,1) and (3,-1). -/
theorem no_threeOne_tail_of_words {bound : Nat}
    (exclude : ∀ {P : Nat} {w : Nat→Bool} {z : Int}, P≤bound → (z=1 ∨ z=-1) →
      ConsistentWord P w → wordDrift P w=(3,z) → False)
    {s : State} {T P : Nat} {v : Point} (hf : FiniteSupport s.board) (hp : 0<P) (hP : P≤bound)
    (h : HighwayFrom s T P v) (hv : ThreeOneDrift v) : False := by
  obtain ⟨r,z,hz,hr⟩ := hv.normal_form
  let t := rotateState r s
  have h' : HighwayFrom t T P (3,z) := by
    have h' := h.rotate r
    rw [hr] at h'
    exact h'
  have hc := periodic_tail_consistent_at_start (finiteSupport_rotate hf r) hp h'
  have hd := UnitDiagonal.wordDrift_of_highway h'
  obtain ⟨u,hu,hdu⟩ := hc.realize_rotated_drift (run t T).dir
  rw [hd,inverse_rotatePoint] at hdu
  exact exclude hP hz hu hdu

/-- A three-cell diagonal displacement needs just one canonical
signed case under quarter turns. -/
def ThreeDiagonalDrift (v : Point) : Prop := v.1.natAbs=3 ∧ v.2.natAbs=3

theorem ThreeDiagonalDrift.normal_form {v : Point} (h : ThreeDiagonalDrift v) :
    ∃ r, rotatePoint r v=(3,-3) := by
  obtain ⟨x,y⟩ := v
  obtain ⟨hx,hy⟩ := h
  have hx' : x=3 ∨ x=-3 := by omega
  have hy' : y=3 ∨ y=-3 := by omega
  rcases hx' with hx'|hx' <;> rcases hy' with hy'|hy'
  · exact ⟨.east,by simp [rotatePoint,hx',hy']⟩
  · exact ⟨.north,by simp [rotatePoint,hx',hy']⟩
  · exact ⟨.south,by simp [rotatePoint,hx',hy']⟩
  · exact ⟨.west,by simp [rotatePoint,hx',hy']⟩

theorem no_threeDiagonal_tail_of_words {bound : Nat}
    (exclude : ∀ {P : Nat} {w : Nat→Bool}, P≤bound →
      ConsistentWord P w → wordDrift P w=(3,-3) → False)
    {s : State} {T P : Nat} {v : Point} (hf : FiniteSupport s.board) (hp : 0<P) (hP : P≤bound)
    (h : HighwayFrom s T P v) (hv : ThreeDiagonalDrift v) : False := by
  obtain ⟨r,hr⟩ := hv.normal_form
  let t := rotateState r s
  have h' : HighwayFrom t T P (3,-3) := by
    have h' := h.rotate r
    rw [hr] at h'
    exact h'
  have hc := periodic_tail_consistent_at_start (finiteSupport_rotate hf r) hp h'
  have hd := UnitDiagonal.wordDrift_of_highway h'
  obtain ⟨u,hu,hdu⟩ := hc.realize_rotated_drift (run t T).dir
  rw [hd,inverse_rotatePoint] at hdu
  exact exclude hP hu hdu

#print axioms ConsistentWord.realize_rotated_drift
#print axioms no_threeOne_tail_of_words
#print axioms no_threeDiagonal_tail_of_words

theorem short_odd_half_period_shape {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P≤134) (hmod : P%4=2)
    (h : HighwayFrom s T P v) :
    (P=126 ∨ P=130 ∨ P=134) ∧ (ThreeOneDrift v ∨ ThreeDiagonalDrift v) := by
  have hmax := h.forty_two_mul_linf hf
  have hax : ¬ (v.1=0 ∨ v.2=0) := fun hv => by
    have ha := h.axial_period_ge_148 hf hp hv
    omega
  have hnx : v.1≠0 := fun he => hax (.inl he)
  have hny : v.2≠0 := fun he => hax (.inr he)
  have hu : ¬ UnitDiagonal.UnitDiagonalDrift v :=
    fun hv => UnitDiagonal.no_unit_diagonal_periodic_tail' hf hp hv h
  have hx := h.x_clock
  have hy := h.y_clock
  unfold ThreeOneDrift ThreeDiagonalDrift UnitDiagonal.UnitDiagonalDrift at *
  omega

theorem no_short_odd_half_period_of_words
    (oblique : ∀ {P : Nat} {w : Nat→Bool} {z : Int}, P≤134 → (z=1 ∨ z=-1) →
      ConsistentWord P w → wordDrift P w=(3,z) → False)
    (diagonal : ∀ {P : Nat} {w : Nat→Bool}, P≤134 →
      ConsistentWord P w → wordDrift P w=(3,-3) → False)
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P≤134) (hmod : P%4=2)
    (h : HighwayFrom s T P v) : False := by
  rcases (short_odd_half_period_shape hf hp hP hmod h).2 with ho|hd
  · exact no_threeOne_tail_of_words oblique hf hp hP h ho
  · exact no_threeDiagonal_tail_of_words diagonal hf hp hP h hd

#print axioms short_odd_half_period_shape
#print axioms no_short_odd_half_period_of_words

end LangtonsAnt
