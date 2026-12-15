import BasinFordDiagonal

/-!
# Attainability and least-period classification at exact equality

Each realizing model starts at time zero. No model here has finite
support, and no result in this file asserts a finite-support highway.
-/
namespace LangtonsAnt.Basin.Ford
open Ripple.Fibre Spray

def Minimal (s : State) (P : Nat) :=
  ∀ {T Q : Nat} {w : Point}, 0<Q → HighwayFrom s T Q w → P≤Q

structure Attains (s : State) (v : Point) : Prop where
  pos : 0<2*peak v
  motion : HighwayFrom s 0 (2*peak v) v
  infinite : ¬FiniteSupport s.board
  untouched : ∀ i, Fresh s i
  volume_eq : ∀ n, volume s n=n
  gain : Grows (volume s) (2*peak v) (2*peak v)
  pigment : Grows (initiallyBlack s) (2*peak v) (peak v)

variable {s : State} {P T K : Nat} {v : Point}

theorem impossible_finite (h : HighwayFrom s T P v) (hp : 0<P) (hk : Grows (volume s) P K)
    (he : K≤2*peak v) : ¬FiniteSupport s.board := by
  intro hf
  have := Basin.discovery hf h hp hk
  have := Weave.positive_peak (h.drift_ne_zero hp)
  omega

theorem attain (h : HighwayFrom s 0 (2*peak v) v) (hv : v≠(0,0)) : Attains s v := by
  have hp : 0<2*peak v := by have := Weave.positive_peak hv;omega
  have hr := (occupied h hp).mpr rfl
  have hk : Grows (volume s) (2*peak v) (2*peak v) :=
    (occupied h hp).mpr ((iff_period h hp hr).mpr rfl)
  have he := Nat.le_refl (2*peak v)
  have hf : ∀ i, Fresh s i := injective h hp hk he
  have hc := black_growth h hp
  rw [color_gain h hp hk he hc] at hc
  refine ⟨hp,h,impossible_finite h hp hk he,hf,?_,hk,hc⟩
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [(counted _ _).mpr (hf _),ih]

theorem realize (hv : v≠(0,0)) (hp : v.1%2=v.2%2) : Attains (Weave.model v) v :=
  attain (Weave.moves hp) hv

theorem exact_iff (v : Point) :
    (∃ s : State, Attains s v) ↔ v≠(0,0) ∧ v.1%2=v.2%2 := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨h.motion.drift_ne_zero h.pos,Ripple.parity h.motion⟩
  · rintro ⟨hv,hp⟩
    exact ⟨_,realize hv hp⟩

theorem two_le (h : HighwayFrom s T P v) (hp : 0<P) : 2≤P := by
  obtain ⟨_,_⟩ := bound h hp ((occupied h hp).mpr rfl)
  have := Weave.positive_peak (h.drift_ne_zero hp)
  omega

theorem minimal_iff (v : Point) :
    (∃ s : State, Attains s v ∧ Minimal s (2*peak v)) ↔
      v≠(0,0) ∧ v.1%2=v.2%2 ∧ (v.1.natAbs≠v.2.natAbs ∨ peak v=1) := by
  constructor
  · rintro ⟨s,h,hm⟩
    refine ⟨h.motion.drift_ne_zero h.pos,Ripple.parity h.motion,?_⟩
    by_cases hd : v.1.natAbs=v.2.natAbs
    · have hh := hm (by decide : 0<2) (diagonal h.motion h.pos rfl hd)
      have := h.pos
      exact Or.inr (by omega)
    exact Or.inl hd
  · rintro ⟨hv,hp,hm⟩
    refine ⟨_,realize hv hp,?_⟩
    intro T Q w hQ h
    rcases hm with hn|he
    · exact Nat.le_of_dvd hQ (Weave.minimal hp hn h)
    · rw [he];exact two_le h hQ

end LangtonsAnt.Basin.Ford
