import BasinGapMotion

/-!
# A sharp strict discovery gap on every translating background

The gain K cannot be exactly 2M+1. If the orbit is not ballistic,
both parities separately contribute at least M+1. The cyclic
eight-step construction attains both floors simultaneously.
-/
namespace LangtonsAnt.Basin.Gap
open Ford Ripple.Fibre Spray

variable {s : State} {P T K : Nat} {v : Point}

theorem gap (h : HighwayFrom s T P v) (hp : 0<P) (hk : Grows (volume s) P K) :
    (K=2*peak v ∧ P=2*peak v) ∨ 2*peak v+2≤K := by
  by_cases he : P=2*peak v
  · exact Or.inl ⟨(iff_period h hp hk).mpr he,he⟩
  obtain ⟨_,_⟩ := both_halves h hp he
  have := sum h hp hk
  exact Or.inr (by omega)

theorem no_one (h : HighwayFrom s T P v) (hp : 0<P) (hk : Grows (volume s) P K) :
    K≠2*peak v+1 := by
  rcases gap h hp hk with hh|hh <;> omega

theorem forced (h : HighwayFrom s T P v) (hp : 0<P) (hk : Grows (volume s) P K)
    (hl : K≤2*peak v+1) : Straight (course s T v) := by
  rw [stride_iff h hp]
  rcases gap h hp hk with hh|hh <;> omega

theorem saturated (h : HighwayFrom s T P v) (hp : 0<P) (hk : Grows (volume s) P K)
    (hh : K=2*peak v+2) :
    half s T P 0=peak v+1 ∧ half s T P 1=peak v+1 := by
  have hne : P≠2*peak v := fun he => by have := (iff_period h hp hk).mpr he;omega
  obtain ⟨_,_⟩ := both_halves h hp hne
  have := sum h hp hk
  omega

theorem rates {f : Nat → Nat} {p q a b : Nat} (hp : Grows f p a) (hq : Grows f q b) :
    a*q=b*p := by
  obtain ⟨N,hN⟩ := hp.multiply q
  obtain ⟨M,hM⟩ := hq.multiply p
  have hh := hN (N+M) (by omega)
  rw [Nat.mul_comm p q,hM _ (by omega)] at hh
  exact (Nat.add_left_cancel hh).symm

theorem Punch.divides (h : HighwayFrom Punch.seed T P v) (hp : 0<P) : 8∣P := by
  have he := rates Punch.black (black_growth h hp)
  rw [Nat.one_mul,Nat.mul_comm _ 8] at he
  exact ⟨_,he⟩

theorem Punch.sharp :
    HighwayFrom Punch.seed 0 8 (2,0) ∧
    Minimal Punch.seed 8 ∧
    Grows (volume Punch.seed) 8 (2*peak (2,0)+2) ∧
    Grows (initiallyBlack Punch.seed) 8 1 ∧
    half Punch.seed 0 8 0=3 ∧ half Punch.seed 0 8 1=3 :=
  ⟨Punch.moves,fun h h' => Nat.le_of_dvd h (Punch.divides h' h),Punch.ticks,Punch.black,
    saturated Punch.moves (by decide) Punch.ticks (by decide)⟩

end LangtonsAnt.Basin.Gap
