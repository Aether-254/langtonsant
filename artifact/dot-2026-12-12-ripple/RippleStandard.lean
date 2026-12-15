import RippleLeast
import Period104Verified

/-! # A single-bit test for eventual standard behavior -/
namespace LangtonsAnt.Ripple
variable {s : State} {T P : Nat} {v : Point}

theorem Periodic.multiple {f : Nat → Bool} (h : Periodic f T P) (d : Nat) :
    Periodic f T (P*d) := by
  intro n hn
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,h _ (by omega)]
    exact ih

theorem standard_periods (h : EventuallyStandard s) :
    Eventual (signal s) P ↔ 104 ∣ P := by
  obtain ⟨T,v,hv,hh,_⟩ := h
  constructor
  · intro hp
    exact (hh.read_period_of_diagonal104 hv).mp hp.to_reads
  · rintro ⟨d,rfl⟩
    exact ⟨T,(emits hh hv).multiple d⟩

theorem standard_iff (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ Eventual (signal s) 104 := by
  constructor
  · exact fun h => (standard_periods h).mpr (Nat.dvd_refl _)
  · intro h
    exact (Period104Certified.standard_iff_periodic_reads hf).mpr h.to_reads

theorem standard_least_iff (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ Least (signal s) 104 := by
  rw [standard_iff hf]
  constructor
  · intro h
    refine ⟨by decide,h,fun P hp hP => ?_⟩
    exact Nat.le_of_dvd hp ((standard_periods ((standard_iff hf).mpr h)).mp hP)
  · exact fun h => h.2.1

theorem conjecture_iff :
    HighwayConjecture ↔ ∀ s, FiniteSupport s.board → Eventual (signal s) 104 :=
  ⟨fun h s hf => (standard_iff hf).mp (h s hf),
    fun h s hf => (standard_iff hf).mpr (h s hf)⟩

end LangtonsAnt.Ripple
