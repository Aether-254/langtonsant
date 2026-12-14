import ObliqueNext

namespace LangtonsAnt.MidPeriod

/-- A terminal-patch emptiness result can exclude every shape with a
three-cell component, irrespective of the other component. -/
def NoThreeEastThrough134 : Prop :=
  ∀ {s : State} {T P : Nat} {y : Int}, FiniteSupport s.board →
    0<P → P≤134 → HighwayFrom s T P (3,y) → False

theorem rotate_three_diagonal {v : Point} (h : ThreeDiagonal v) :
    ∃ r : Direction, ∃ a : Int,
      (a=3 ∨ a= -3) ∧ rotatePoint r v=(3,a) := by
  obtain ⟨hx,hy⟩ := h
  rcases hx with hx|hx
  · exact ⟨.north,v.2,hy,Prod.ext hx rfl⟩
  · refine ⟨.south,-v.2,by omega,?_⟩
    exact Prod.ext (by change -v.1=3;omega) rfl

theorem translation_roster_below_138_of_dawn
    (dawn : NoThreeEastThrough134)
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<138)
    (h : HighwayFrom s T P v) :
    (P=104 ∧ EventuallyStandard s) ∨
      (DiagonalDrift v ∧ (P=128 ∨ P=132 ∨ P=136)) := by
  rcases translation_roster_below_138_of_oblique
      (fun {_ _} hP' hw q hd => by
        obtain ⟨t,ht,hh,_⟩ := hw.realizable hw.period_pos
        rw [hd] at hh
        cases q
        · exact dawn ht hw.period_pos hP' hh
        · exact dawn ht hw.period_pos hP' hh) hf hp hP h with h₀|h₁|⟨h₃,hP'⟩
  · exact .inl h₀
  · exact .inr h₁
  · obtain ⟨r,y,_,hr⟩ := rotate_three_diagonal h₃
    have ht := h.rotate r
    rw [hr] at ht
    exact (dawn (finiteSupport_rotate hf r) hp (by omega) ht).elim

theorem physical_period_below_128_of_dawn
    (dawn : NoThreeEastThrough134)
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<128)
    (h : HighwayFrom s T P v) : P=104 ∧ EventuallyStandard s := by
  rcases translation_roster_below_138_of_dawn dawn hf hp (by omega) h with h₀|h₁
  · exact h₀
  · exact False.elim (by have := h₁.2;omega)

theorem physical_period_below_136_of_dawn
    (dawn : NoThreeEastThrough134)
    (wide : ∀ P≤132, DriftSpanBound P 2)
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<136)
    (h : HighwayFrom s T P v) : P=104 ∧ EventuallyStandard s := by
  by_cases hs : EventuallyStandard s
  · refine ⟨?_,hs⟩
    obtain ⟨U,w,hw,hU⟩ := hs
    have hd := hU.1.period_dvd_of_diagonal104 hw h
    omega
  · have ht := nonstandard_cases_below_148 hf hp (by omega) h hs
    rcases ht with ⟨hd,hm⟩|⟨hd|hd,hm⟩
    · exact (hs (diagonal_captured (wide P (by omega)) (by omega) (by omega) hd hf h)).elim
    · obtain ⟨r,q,hr⟩ := rotate_three_one hd
      have ht := h.rotate r
      rw [hr] at ht
      cases q
      · exact (dawn (finiteSupport_rotate hf r) hp (by omega) ht).elim
      · exact (dawn (finiteSupport_rotate hf r) hp (by omega) ht).elim
    · obtain ⟨r,a,_,hr⟩ := rotate_three_diagonal hd
      have ht := h.rotate r
      rw [hr] at ht
      exact (dawn (finiteSupport_rotate hf r) hp (by omega) ht).elim

#print axioms translation_roster_below_138_of_dawn
#print axioms physical_period_below_128_of_dawn
#print axioms physical_period_below_136_of_dawn
end LangtonsAnt.MidPeriod
