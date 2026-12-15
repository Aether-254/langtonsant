import HaloComplete
import AxialPeriod156

namespace LangtonsAnt.MidPeriod

theorem halo_roster_below_150 {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<150) (h : HighwayFrom s T P v) :
    (P=104 ∧ EventuallyStandard s) ∨
      (DiagonalDrift v ∧ (P=136 ∨ P=140 ∨ P=144 ∨ P=148)) := by
  by_cases hlt : P<148
  · rcases halo_roster_below_148 hf hp hlt h with hs|⟨hd,hp'⟩
    · exact .inl hs
    · exact .inr ⟨hd,by omega⟩
  have hx := h.x_clock
  have hy := h.y_clock
  have he : P=148 := by omega
  have hmax := h.forty_two_mul_linf hf
  have hxm : 42 * v.1.natAbs ≤ P :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)) hmax
  have hym : 42 * v.2.natAbs ≤ P :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)) hmax
  have hn : ¬(v.1=0 ∨ v.2=0) := fun hv => by
    have := h.axial_period_ge_156 hf hp hv
    omega
  have hvx : v.1≠0 := fun hz => hn (.inl hz)
  have hvy : v.2≠0 := fun hz => hn (.inr hz)
  refine .inr ⟨?_,.inr (.inr (.inr he))⟩
  unfold DiagonalDrift
  constructor <;> omega

theorem period_below_150_of_four_spans
    (h136 : DriftSpanBound 136 2) (h140 : DriftSpanBound 140 2)
    (h144 : DriftSpanBound 144 2) (h148 : DriftSpanBound 148 2)
    {s : State} {T P : Nat} {v : Point} (hf : FiniteSupport s.board)
    (hp : 0<P) (hP : P<150) (h : HighwayFrom s T P v) :
    P=104 ∧ EventuallyStandard s := by
  rcases halo_roster_below_150 hf hp hP h with hs|⟨hd,hits⟩
  · exact hs
  have hspan : DriftSpanBound P 2 := by
    rcases hits with rfl|rfl|rfl|rfl
    · exact h136
    · exact h140
    · exact h144
    · exact h148
  obtain ⟨U,z,hz,hu⟩ := diagonal_captured hspan (by omega) (by decide) hd hf h
  have hdiv := hu.1.period_dvd_of_diagonal104 hz h
  exact ⟨by omega,⟨U,z,hz,hu⟩⟩

theorem read_period_below_150_of_four_spans
    (h136 : DriftSpanBound 136 2) (h140 : DriftSpanBound 140 2)
    (h144 : DriftSpanBound 144 2) (h148 : DriftSpanBound 148 2)
    {s : State} {T P : Nat} (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<150)
    (h : ∀ n≥T, readColor s (n+P)=readColor s n) :
    P=104 ∧ EventuallyStandard s := by
  obtain ⟨v,hv⟩ := highwayFrom_iff_reads.2 h
  exact period_below_150_of_four_spans h136 h140 h144 h148 hf hp hP hv

theorem consistent_period_below_150_of_four_spans
    (h136 : DriftSpanBound 136 2) (h140 : DriftSpanBound 140 2)
    (h144 : DriftSpanBound 144 2) (h148 : DriftSpanBound 148 2)
    {P : Nat} {w : Nat→Bool} (h : ConsistentWord P w) (hP : P<150) : P=104 := by
  obtain ⟨s,hf,hh,_⟩ := h.realizable h.period_pos
  exact (period_below_150_of_four_spans h136 h140 h144 h148 hf h.period_pos hP hh).1

#print axioms halo_roster_below_150
#print axioms period_below_150_of_four_spans
#print axioms read_period_below_150_of_four_spans
#print axioms consistent_period_below_150_of_four_spans
end LangtonsAnt.MidPeriod
