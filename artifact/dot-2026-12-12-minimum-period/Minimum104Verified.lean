import PaddedSpan
import NinePeriod
import ShortPeriodGlobal
import Period104Verified

namespace LangtonsAnt.Period104Certified

theorem oblique102_impossible : ExcludeOblique102 :=
  excludeOblique102_of_clock38 (fun hf h => h.thirty_eight_mul_linf hf)

theorem no_smaller_translation {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hh : HighwayFrom s T P v) :
    104≤P :=
  hh.no_short_period_of_shape
    (fun {Q} hP {w} hc hd => RankPorts.short_layerWidth_le_thirteen (P:=Q) (w:=w) hP hc hd)
    oblique102_impossible hf hp

theorem no_smaller_consistent_word {P : Nat} {w : Nat → Bool} (h : ConsistentWord P w) :
    104≤P :=
  h.no_short_period_of_shape
    (fun {Q} hP {w} hc hd => RankPorts.short_layerWidth_le_thirteen (P:=Q) (w:=w) hP hc hd)
    oblique102_impossible

theorem no_smaller_read_period {s : State} {T P : Nat}
    (hf : FiniteSupport s.board) (hp : 0<P)
    (h : ∀ n≥T, readColor s (n+P)=readColor s n) :
    104≤P := by
  obtain ⟨v,hv⟩ := highwayFrom_iff_reads.2 h
  exact no_smaller_translation hf hp hv

theorem minimum_attained :
    ∃ s : State, FiniteSupport s.board ∧ ∃ T v, HighwayFrom s T 104 v :=
  ⟨blank, ⟨[],by simp [blank]⟩,12080,(-2,-2),blank_highway⟩

#print axioms oblique102_impossible
#print axioms no_smaller_translation
#print axioms no_smaller_consistent_word
#print axioms no_smaller_read_period
#print axioms minimum_attained

end LangtonsAnt.Period104Certified
