import ShortDrifts
import ThreeColumnEquality
import EightPeriod

namespace LangtonsAnt

theorem HighwayFrom.short_drift_trichotomy_34 {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hp : 0<P) (hu : P≤105) :
    DiagonalDrift v ∨ (TwoCellAxialDrift v ∧ P%8=4 ∧ 68≤P) ∨
      (ThreeOneDrift v ∧ P=102) := by
  rcases h.short_drift_trichotomy hf hp hu with hd | ⟨ha,hm,_⟩ | ⟨ho,hPs⟩
  · exact .inl hd
  · exact .inr (.inl ⟨ha,hm,h.sixty_eight_le_period hf hp⟩)
  · have h34 := h.thirty_four_mul_linf hf
    have hP : 102≤P := by unfold ThreeOneDrift at ho; omega
    exact .inr (.inr ⟨ho,by omega⟩)

theorem ConsistentWord.short_drift_trichotomy_34 {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hu : P≤105) :
    DiagonalDrift (wordDrift P w) ∨ (TwoCellAxialDrift (wordDrift P w) ∧ P%8=4 ∧ 68≤P) ∨
      (ThreeOneDrift (wordDrift P w) ∧ P=102) :=
  (h.realization_highway h.period_pos).short_drift_trichotomy_34 (wordRealization_finite P w) h.period_pos hu

open EastExcursionReplay

/-- In each genuinely oblique short candidate, rotate along its faster
axis. Every sufficiently far cut perpendicular to that axis has exactly
nine forward entries. No finite prefix can ever make ten such entries. -/
theorem HighwayFrom.short_oblique_exact_nine {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hp : 0<P) (hu : P≤105)
    (hd : ThreeOneDrift v) :
    P=102 ∧ ∃ r : Direction, ∃ a : Int, a.natAbs=1 ∧ rotatePoint r v=(3,a) ∧
      let t := run (rotateState r s) T
      ∃ A : Int, ∀ X≥A,
        (∀ N, (eastEntries X t N).length≤9) ∧
        (∀ N, X+13≤(run t N).pos.1 → (eastEntries X t N).length=9) := by
  have hclock := h.thirty_four_mul_linf hf
  have hmod := h.x_clock
  have hP : P=102 := by unfold ThreeOneDrift at hd; omega
  subst P
  obtain ⟨r,a,ha,hr⟩ : ∃ r : Direction, ∃ a : Int, a.natAbs=1 ∧ rotatePoint r v=(3,a) := by
    rcases hd with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · by_cases hx₀ : v.1=3
      · exact ⟨.north,v.2,hy,Prod.ext hx₀ rfl⟩
      · refine ⟨.south,-v.2,by omega,?_⟩
        apply Prod.ext <;> simp [rotatePoint] <;> omega
    · by_cases hy₀ : v.2=3
      · exact ⟨.east,-v.1,by omega,Prod.ext hy₀ rfl⟩
      · refine ⟨.west,v.1,hx,?_⟩
        apply Prod.ext <;> simp [rotatePoint] <;> omega
  let t := run (rotateState r s) T
  have ht := h.rotate r
  rw [hr] at ht
  have hh : HighwayFrom t 0 102 (3,a) := by
    intro n _
    have hh := ht (T+n) (by omega)
    simpa only [t,←run_add,Nat.add_assoc] using hh
  have hft : FiniteSupport t.board := finiteSupport_run _ (finiteSupport_rotate hf r) T
  exact ⟨rfl,r,a,ha,hr,FreshPieces.three_columns_exact_nine
    FreshPieces.Eight.ninth_transfer hh hft⟩

#print axioms HighwayFrom.short_drift_trichotomy_34
#print axioms HighwayFrom.short_oblique_exact_nine

end LangtonsAnt
