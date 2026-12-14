import DawnTrap
import DawnBridge

namespace LangtonsAnt.MidPeriod
open FreshPieces.Dawn

theorem no_three_east_of_dawn (ready : Certificate) : NoThreeEastThrough134 := by
  intro s T P y hf hp hP h
  have hq := rotated_lower ready h hf (Or.inl (by decide : (3:Int).natAbs=3))
  omega

theorem period_below_128_assuming_dawn (ready : Certificate)
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<128)
    (h : HighwayFrom s T P v) : P=104 ∧ EventuallyStandard s :=
  physical_period_below_128_of_dawn (no_three_east_of_dawn ready) hf hp hP h

theorem read_period_below_128_assuming_dawn (ready : Certificate)
    {s : State} {T P : Nat}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<128)
    (h : ∀ n≥T, readColor s (n+P)=readColor s n) : P=104 ∧ EventuallyStandard s := by
  obtain ⟨v,hv⟩ := highwayFrom_iff_reads.2 h
  exact period_below_128_assuming_dawn ready hf hp hP hv

theorem consistent_period_below_128_assuming_dawn (ready : Certificate)
    {P : Nat} {w : Nat→Bool} (h : ConsistentWord P w) (hP : P<128) : P=104 := by
  obtain ⟨s,hf,hh,_⟩ := h.realizable h.period_pos
  exact (period_below_128_assuming_dawn ready hf h.period_pos hP hh).1

#print axioms no_three_east_of_dawn
#print axioms period_below_128_assuming_dawn
#print axioms read_period_below_128_assuming_dawn
#print axioms consistent_period_below_128_assuming_dawn

end LangtonsAnt.MidPeriod
