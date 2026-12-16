import BasinSpliceTen

/-!
# Exact class phases for the ten-step example

The steady discoveries are at the four listed phases. Exactly
one of them has a dark initial read. The primitive period follows
already from the four discovery bits.
-/
namespace LangtonsAnt.Basin.Splice.Unit
open Ripple.Fibre Spray

variable {Q : Nat}

theorem phases : rankZeroReps 10 (readColor seed)=[0,1,4,9] := by decide +kernel

theorem gain : Grows (volume seed) 10 4 :=
  (class_count moves (by decide)).mpr (by rw [phases];rfl)

theorem pigment : Grows (initiallyBlack seed) 10 1 := by
  have he : (dark 10 (readColor seed)).length=1 := by
    rw [dark,phases];decide +kernel
  have hh := black_growth moves (by decide)
  rwa [run_zero,he] at hh

theorem primitive : Beat seed Q ↔ 10∣Q := by
  constructor
  · intro hb
    obtain ⟨k,hk⟩ := hb.growth
    have hh := gain.rate hk
    by_cases hd : Q%10=5
    · obtain ⟨N,hN⟩ := hb
      have h₀ := (block_fresh moves (by decide) (K:=20+N) (by omega)
        (by decide : 0<10)).mpr (by decide +kernel)
      have hshift := (hN (10*(20+N)+0) (by omega)).mpr h₀
      rw [show 10*(20+N)+0+Q=10*(20+N+Q/10)+5 by omega] at hshift
      have h₅ := (block_fresh moves (by decide) (K:=20+N+Q/10) (by omega)
        (by decide : 5<10)).mp hshift
      exact False.elim ((by decide +kernel : Drift.stableRank 10 (readColor seed) 5≠0) h₅)
    · omega
  · rintro ⟨k,rfl⟩;exact (gain.multiply k).beat

theorem minimal : Ford.Minimal seed 10 :=
  fun hq h => Nat.le_of_dvd hq (primitive.mp ((occupied h hq).mpr rfl).beat)

theorem halves (T : Nat) :
    Gap.half seed T 10 0=2 ∧ Gap.half seed T 10 1=2 := by
  have hh : HighwayFrom seed T 10 (1,1) := fun n _ => moves n (Nat.zero_le _)
  exact Gap.saturated hh (by decide) gain (by decide)

theorem infinite : ¬FiniteSupport seed.board := by
  intro hf
  exact (by decide : ¬6*peak (1,1)≤4) (Basin.discovery hf moves (by decide) gain)

end LangtonsAnt.Basin.Splice.Unit
