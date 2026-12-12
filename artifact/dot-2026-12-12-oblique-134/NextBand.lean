import MidPeriodCases
import Period126Verified

namespace LangtonsAnt.MidPeriod
open Period104Certified

theorem nonstandard_cases_below_148 {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<148)
    (h : HighwayFrom s T P v) (hs : ¬EventuallyStandard s) :
    (DiagonalDrift v ∧ (P=128 ∨ P=132 ∨ P=136 ∨ P=140 ∨ P=144)) ∨
    ((ThreeOneDrift v ∨ ThreeDiagonal v) ∧
      (P=126 ∨ P=130 ∨ P=134 ∨ P=138 ∨ P=142 ∨ P=146)) := by
  have hlo := nonstandard_period_at_least_126 hf hp h hs
  rcases shape_below_148 hf hp hP h with ⟨hd,hm⟩|⟨hd,_,hm⟩
  · exact .inl ⟨hd,by omega⟩
  · exact .inr ⟨hd,by omega⟩

def ObliqueExclusionThrough (Pmax : Nat) : Prop :=
  ∀ {P} {w : Nat→Bool}, P≤Pmax → ConsistentWord P w → ∀ q : Bool,
    wordDrift P w = (if q then (3,-1) else (3,1)) → False

theorem period_below_136_of_certificates
    (diag128 : DriftSpanBound 128 2) (diag132 : DriftSpanBound 132 2)
    (diag126 : DriftSpanBound 126 3) (diag130 : DriftSpanBound 130 3)
    (diag134 : DriftSpanBound 134 3)
    (oblique : ObliqueExclusionThrough 134)
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<136)
    (h : HighwayFrom s T P v) : P=104 ∧ EventuallyStandard s := by
  apply period_below_of_certificates (B:=136) (by decide) _ _ _ hf hp hP h
  · intro Q hq hh
    by_cases hle : Q≤124
    · exact checked_band124 Q hle
    · have he : Q=128 ∨ Q=132 := by omega
      rcases he with rfl|rfl
      · exact diag128
      · exact diag132
  · intro Q hq hl hh
    have he : Q=126 ∨ Q=130 ∨ Q=134 := by omega
    rcases he with rfl|rfl|rfl
    · exact fun {w} => diag126 (w:=w)
    · exact fun {w} => diag130 (w:=w)
    · exact fun {w} => diag134 (w:=w)
  · intro Q w hq hl hc q he
    by_cases hle : Q≤134
    · exact oblique hle hc q he
    · obtain ⟨t,ht,hh,_⟩ := hc.realizable hc.period_pos
      have hclock := hh.x_clock
      omega

/-- Eliminating only the canonical three-diagonal period 126 and
the two oriented oblique words at 126 suffices for the next step. -/
theorem period_below_128_of_certificates (diag126 : DriftSpanBound 126 3)
    (oblique : ObliqueExclusionThrough 126)
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<128)
    (h : HighwayFrom s T P v) : P=104 ∧ EventuallyStandard s := by
  apply period_below_of_certificates (B:=128) (by decide) _ _ _ hf hp hP h
  · intro Q hq hh
    exact checked_band124 Q (by omega)
  · intro Q hq hl hh
    have he : Q=126 := by omega
    subst Q
    exact fun {w} => diag126 (w:=w)
  · intro Q w hq hl hc q he
    by_cases hle : Q≤126
    · exact oblique hle hc q he
    · obtain ⟨t,ht,hh,_⟩ := hc.realizable hc.period_pos
      have hclock := hh.x_clock
      omega

#print axioms nonstandard_cases_below_148
#print axioms period_below_136_of_certificates
#print axioms period_below_128_of_certificates

end LangtonsAnt.MidPeriod
