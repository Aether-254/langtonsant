import PrefixClock
import DoubleRecordPeriod
import DoubleRecordWideCertificate

namespace LangtonsAnt.FrontClock.Double

theorem two_period_ge_fiftySix {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hh : HighwayFrom s T P v)
    (hd : max v.1.natAbs v.2.natAbs = 2) : 56 ≤ P := by
  have turn (r : Direction) (hx : (rotatePoint r v).1 = 2)
      (hy : (rotatePoint r v).2.natAbs ≤ 2) : 56 ≤ P := by
    obtain ⟨_,_,_,hw⟩ := extract (finiteSupport_rotate hf r) (hh.rotate r) hx hy 0
    have := sound wide hw
    have := period_mod_four (hh.rotate r)
    omega
  have : v.1 = 2 ∨ v.1 = -2 ∨ v.2 = 2 ∨ v.2 = -2 := by omega
  rcases this with h | h | h | h
  · apply turn .north <;> simp only [rotatePoint] <;> omega
  · apply turn .south <;> simp only [rotatePoint] <;> omega
  · apply turn .east <;> simp only [rotatePoint] <;> omega
  · apply turn .west <;> simp only [rotatePoint] <;> omega

end LangtonsAnt.FrontClock.Double

namespace LangtonsAnt.FrontClock.Prefix

/-- The prefix speed bound excludes every larger drift at a period below
66; only the separately certified two-column case is needed below 56. -/
theorem universal_period_bound {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hP : 0 < P) (hh : HighwayFrom s T P v) :
    56 ≤ P := by
  have := Refined.linf_ge_two hf hP hh
  have := period_ge_twentyTwo_linf hf hh
  by_cases h : max v.1.natAbs v.2.natAbs = 2
  · exact Double.two_period_ge_fiftySix hf hh h
  · omega

theorem consistent_word_bound {P : Nat} {w : Nat → Bool} (h : ConsistentWord P w) :
    56 ≤ P ∧ 22 * max (wordDrift P w).1.natAbs (wordDrift P w).2.natAbs ≤ P := by
  obtain ⟨s,hf,hh,_⟩ := h.realizable h.period_pos
  exact ⟨universal_period_bound hf h.period_pos hh,period_ge_twentyTwo_linf hf hh⟩

end LangtonsAnt.FrontClock.Prefix
