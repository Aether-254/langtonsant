import SearchCorrect
import PrefixBounds

namespace LangtonsAnt.DiagonalStrip.Fresh.Search

/-- The eight-excursion quotient gives the smaller executable cutoff
for either diagonal orientation. -/
theorem quotient_cap : ReadCap 10 Prefix.lengthCap := by
  intro s hf hs
  obtain ⟨a,B,S,hs⟩ := hs
  have hrotate : ∃ r : Direction, ∀ n, S ≤ n →
      B ≤ weight (run (rotateState r s) n).pos ∧ weight (run (rotateState r s) n).pos ≤ B+10 := by
    cases a
    · refine ⟨.west,fun n hn => ?_⟩
      rw [rotate_run]
      have hh := hs n hn
      simp only [transverse, Bool.false_eq_true, ite_false] at hh
      change B ≤ -(run s n).pos.2 + (run s n).pos.1 ∧
        -(run s n).pos.2 + (run s n).pos.1 ≤ B+10
      omega
    · refine ⟨.north,fun n hn => ?_⟩
      rw [rotate_run]
      exact hs n hn
  obtain ⟨r,hr⟩ := hrotate
  obtain ⟨t,q,_,hq,_,_,_,hu,_,he⟩ :=
    Prefix.compressed_bounds _ B S (finiteSupport_rotate hf r) hr
  exact ⟨t,q,hq,hu,by simpa only [rotate_readColor] using he⟩

theorem width_ten_iff :
    bounded 10 631114168693539960 = none ↔
      ∀ s : State, FiniteSupport s.board → CapturedAtWidth 10 s → EventuallyStandard s :=
  bounded_iff_of_cap quotient_cap

#print axioms width_ten_iff
end LangtonsAnt.DiagonalStrip.Fresh.Search
