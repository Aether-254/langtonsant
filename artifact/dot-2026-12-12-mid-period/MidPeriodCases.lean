import DiagonalCapture
import ShortDrifts

namespace LangtonsAnt.MidPeriod

/-- Signed equal-component three-cell translations. -/
def ThreeDiagonal (v : Point) : Prop :=
  (v.1=3 ∨ v.1= -3) ∧ (v.2=3 ∨ v.2= -3)

/-- All drift shapes below the first possible axial period. -/
theorem shape_below_148 {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<148)
    (h : HighwayFrom s T P v) :
    (DiagonalDrift v ∧ P%4=0) ∨
    ((ThreeOneDrift v ∨ ThreeDiagonal v) ∧ 126≤P ∧ P%4=2) := by
  have hmax := h.forty_two_mul_linf hf
  have hxm : 42 * v.1.natAbs ≤ P :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)) hmax
  have hym : 42 * v.2.natAbs ≤ P :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)) hmax
  have hu : ¬UnitDiagonal.UnitDiagonalDrift v :=
    fun hv => UnitDiagonal.no_unit_diagonal_periodic_tail' hf hp hv h
  have hn : ¬(v.1=0 ∨ v.2=0) := fun hv => (by
    have := h.axial_period_ge_148 hf hp hv
    omega)
  have hx := h.x_clock
  have hy := h.y_clock
  have hvx : v.1≠0 := fun hz => hn (.inl hz)
  have hvy : v.2≠0 := fun hz => hn (.inr hz)
  by_cases he : P%4=0
  · left
    refine ⟨?_,he⟩
    unfold DiagonalDrift
    constructor <;> omega
  · have hm : P%4=2 := by omega
    have hxv : v.1.natAbs=1 ∨ v.1.natAbs=3 := by omega
    have hyv : v.2.natAbs=1 ∨ v.2.natAbs=3 := by omega
    right
    refine ⟨?_,?_,hm⟩
    · rcases hxv with h₁|h₃ <;> rcases hyv with h₁'|h₃'
      · exact (hu (by unfold UnitDiagonal.UnitDiagonalDrift; omega)).elim
      · exact .inl (.inr ⟨h₁,h₃'⟩)
      · exact .inl (.inl ⟨h₃,h₁'⟩)
      · exact .inr ⟨by omega,by omega⟩
    · rcases hxv with h₁|h₃ <;> rcases hyv with h₁'|h₃'
      · exact (hu (by unfold UnitDiagonal.UnitDiagonalDrift; omega)).elim
      · omega
      · omega
      · omega

/-- The translate with fast component three can always be rotated with
its fast axis pointing east; this requires no reflection. -/
theorem rotate_three_one {v : Point} (hd : ThreeOneDrift v) :
    ∃ r : Direction, ∃ q : Bool,
      rotatePoint r v = if q then (3,-1) else (3,1) := by
  suffices ∃ r : Direction, ∃ a : Int, a.natAbs=1 ∧ rotatePoint r v=(3,a) by
    obtain ⟨r,a,ha,hr⟩ := this
    by_cases hn : a = -1
    · exact ⟨r,true,by simpa [hn] using hr⟩
    · have hp : a=1 := by omega
      exact ⟨r,false,by simpa [hp] using hr⟩
  rcases hd with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · by_cases hx₀ : v.1=3
    · exact ⟨.north,v.2,hy,Prod.ext hx₀ rfl⟩
    · refine ⟨.south,-v.2,by omega,?_⟩
      apply Prod.ext <;> simp [rotatePoint] <;> omega
  · by_cases hy₀ : v.2=3
    · refine ⟨.east,-v.1,by omega,?_⟩
      apply Prod.ext <;> simp [rotatePoint] <;> omega
    · refine ⟨.west,v.1,hx,?_⟩
      apply Prod.ext <;> simp [rotatePoint] <;> omega

/-- Passing from a physical oblique tail to a cyclic word with a north
heading costs no shift in period and preserves the normalized drift. -/
theorem word_of_three_one {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 6<P)
    (hd : ThreeOneDrift v) (h : HighwayFrom s T P v) :
    ∃ w, ConsistentWord P w ∧ ∃ q : Bool,
      wordDrift P w = if q then (3,-1) else (3,1) := by
  obtain ⟨r,q,hrot⟩ := rotate_three_one hd
  let t := rotateState r s
  have ht := h.rotate r
  change HighwayFrom t T P (rotatePoint r v) at ht
  rw [hrot] at ht
  have ht' : ∃ j, (run t (T+j)).dir=.north := by
    apply Classical.byContradiction
    intro hn
    have hmod := ht.x_clock
    have heven : 2*(P/2)=P := by
      cases q <;> simp at hmod <;> omega
    have hnn (j : Nat) (h₁ : 0<j) (h₂ : j≤2*(P/2)) :
        (run (run t T) j).dir≠.north := by
      rw [←run_add]
      intro hj
      exact hn ⟨j,hj⟩
    have hyp := no_north_interval (run t T) (P/2) hnn
    rw [←run_add,heven] at hyp
    have he := congrArg Prod.snd (ht T (Nat.le_refl _)).1
    cases q <;> simp at he <;> omega
  obtain ⟨j,hj⟩ := ht'
  let U := T+j
  let w := fun i => readColor t (U+i)
  have hu : HighwayFrom t U P (if q then (3,-1) else (3,1)) :=
    fun n hn => ht n (by dsimp [U] at hn;omega)
  have hw : ConsistentWord P w := periodic_tail_consistent_at_start
    (finiteSupport_rotate hf r) (by omega) hu
  refine ⟨w,hw,q,?_⟩
  change (run t U).dir=.north at hj
  rw [show w=(fun i=>readColor t (U+i)) from rfl,
    UnitDiagonal.wordDrift_of_highway hu,hj]
  cases q <;> rfl

/-- A pure Lean bridge for the next period band. Numerical span or
oblique certificates are hypotheses, not asserted here. -/
theorem period_below_of_certificates {B : Nat} (hB : B≤148)
    (band₂ : ∀ P<B, P%4=0 → DriftSpanBound P 2)
    (band₃ : ∀ P<B, 126≤P → P%4=2 → DriftSpanBound P 3)
    (oblique : ∀ {P} {w : Nat → Bool}, P<B → 126≤P →
      ConsistentWord P w → ∀ q : Bool,
        wordDrift P w = (if q then (3,-1) else (3,1)) → False)
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<B)
    (h : HighwayFrom s T P v) : P=104 ∧ EventuallyStandard s := by
  have hs : EventuallyStandard s := by
    rcases shape_below_148 hf hp (by omega) h with ⟨h₂,hm⟩ | ⟨hₒ|h₃,hlo,hm⟩
    · have hb := h.seventy_six_le_period hf hp
      exact diagonal_captured (band₂ P hP hm) (by omega) (by omega) h₂ hf h
    · obtain ⟨w,hw,q,hq⟩ := word_of_three_one hf (by omega) hₒ h
      exact (oblique hP hlo hw q hq).elim
    · exact diagonal_captured (band₃ P hP hlo hm) (by omega) (by omega) h₃ hf h
  refine ⟨?_,hs⟩
  obtain ⟨U,w,hw,hU⟩ := hs
  have hd := hU.1.period_dvd_of_diagonal104 hw h
  omega

#print axioms shape_below_148
#print axioms rotate_three_one
#print axioms word_of_three_one
#print axioms period_below_of_certificates

end LangtonsAnt.MidPeriod
