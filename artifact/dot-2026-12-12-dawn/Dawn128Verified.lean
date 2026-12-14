import DawnObstruction
import DawnCertificate

namespace LangtonsAnt.MidPeriod

theorem checked_dawn : NoThreeEastThrough134 :=
  no_three_east_of_dawn FreshPieces.Dawn.checked

/-- Up to 127 steps, the only positive finite-support translation period
is 104, and its trajectory eventually enters the standard highway. -/
theorem physical_period_below_128
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<128)
    (h : HighwayFrom s T P v) : P=104 ∧ EventuallyStandard s :=
  period_below_128_assuming_dawn FreshPieces.Dawn.checked hf hp hP h

theorem read_period_below_128
    {s : State} {T P : Nat}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<128)
    (h : ∀ n≥T, readColor s (n+P)=readColor s n) : P=104 ∧ EventuallyStandard s :=
  read_period_below_128_assuming_dawn FreshPieces.Dawn.checked hf hp hP h

theorem consistent_period_below_128
    {P : Nat} {w : Nat→Bool} (h : ConsistentWord P w) (hP : P<128) : P=104 :=
  consistent_period_below_128_assuming_dawn FreshPieces.Dawn.checked h hP

theorem translation_roster_below_138_checked
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<138)
    (h : HighwayFrom s T P v) :
    (P=104 ∧ EventuallyStandard s) ∨
      (DiagonalDrift v ∧ (P=128 ∨ P=132 ∨ P=136)) :=
  translation_roster_below_138_of_dawn checked_dawn hf hp hP h

#print axioms checked_dawn
#print axioms physical_period_below_128
#print axioms read_period_below_128
#print axioms consistent_period_below_128
#print axioms translation_roster_below_138_checked

end LangtonsAnt.MidPeriod
