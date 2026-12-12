import MeanGrowth
import SearchCorrect

/-! Complete record-prefix cutoff for capture in either diagonal direction. -/

namespace LangtonsAnt.DiagonalStrip.Mean
open Fresh.Search

theorem read_cap (W : Nat) : ReadCap W (periodLimit W) := by
  intro s hf hs
  obtain ⟨a,B,S,hs⟩ := hs
  have hrotate : ∃ r : Direction, ∀ n, S ≤ n →
      B ≤ weight (run (rotateState r s) n).pos ∧ weight (run (rotateState r s) n).pos ≤ B+W := by
    cases a
    · refine ⟨.west,fun n hn => ?_⟩
      rw [rotate_run]
      have hh := hs n hn
      simp only [transverse, Bool.false_eq_true, ite_false] at hh
      change B ≤ -(run s n).pos.2 + (run s n).pos.1 ∧
        -(run s n).pos.2 + (run s n).pos.1 ≤ B+W
      omega
    · refine ⟨.north,fun n hn => ?_⟩
      rw [rotate_run]
      exact hs n hn
  obtain ⟨r,hr⟩ := hrotate
  obtain ⟨t,p,_,hp,_,_,_,hu,_,he⟩ :=
    effective_bounds _ B W S (finiteSupport_rotate hf r) hr
  exact ⟨t,p,hp,hu,by simpa only [rotate_readColor] using he⟩

theorem root_length {W : Nat} {b : List Bool} (hb : b ∈ Fresh.roots W) :
    b.length ≤ periodLimit W := by
  obtain ⟨hs,hr⟩ := geometric_candidate_realizes (Fresh.mem_geometric_of_root hb)
  obtain ⟨t,q,hq,hl,he⟩ := read_cap W _ (wordRealization_finite _ _) hs
  have hp := (Fresh.mem_roots.mp hb).2.2.least
  refine Nat.le_trans (RootTail.eventual_period_bounds_least (N := t) hp hq ?_) hl
  intro n hn
  have hh := he (n-t)
  rw [show t+(n-t)=n by omega,hr,hr] at hh
  exact hh

theorem bounded_iff (W : Nat) :
    bounded W (periodLimit W) = none ↔
      ∀ s : State, FiniteSupport s.board → CapturedAtWidth W s → EventuallyStandard s :=
  bounded_iff_of_cap (read_cap W)

theorem bounded_twelve :
    bounded 12 (2^146 * 286) = none ↔
      ∀ s : State, FiniteSupport s.board → CapturedAtWidth 12 s → EventuallyStandard s := by
  have he : periodLimit 12 = 2^146 * 286 := by decide +kernel
  rw [← he]
  exact bounded_iff 12

end LangtonsAnt.DiagonalStrip.Mean
