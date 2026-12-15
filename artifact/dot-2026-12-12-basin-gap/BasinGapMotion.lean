import BasinGapPulse

/-! Full translated motion and the rank-zero census of the example. -/
namespace LangtonsAnt.Basin.Gap.Punch
open Ripple.Fibre Spray

theorem entries (k : Nat) : Entry seed (8*k) (2*k) := by
  induction k with
  | zero => exact initial
  | succ k ih =>
    rw [Nat.mul_succ,Int.natCast_succ,Int.mul_add,Int.mul_one]
    exact (visit ih).1

theorem moves : HighwayFrom seed 0 8 (2,0) := by
  intro n _
  obtain ⟨k,i,hi,rfl⟩ : ∃ k i : Nat, i<8 ∧ n=8*k+i := ⟨n/8,n%8,by omega,by omega⟩
  obtain ⟨p₁,d₁⟩ := (visit (entries k)).2 i hi
  obtain ⟨p₂,d₂⟩ := (visit (entries (k+1))).2 i hi
  rw [show 8*k+i+8=8*(k+1)+i by omega,p₁,d₁,p₂,d₂]
  exact ⟨Prod.ext (by simp only [vec,Int.natCast_succ];omega) (by simp [vec]),rfl⟩

theorem phases : rankZeroReps 8 (readColor seed)=[0,1,2,5,6,7] := by decide +kernel

theorem ticks : Grows (volume seed) 8 6 := by
  apply (class_count moves (by decide)).mpr
  rw [phases]
  rfl

theorem black : Grows (initiallyBlack seed) 8 1 := by
  have he : (dark 8 (readColor seed)).length=1 := by
    rw [dark,phases]
    decide +kernel
  have hh := black_growth moves (by decide)
  rwa [run_zero,he] at hh

theorem infinite : ¬FiniteSupport seed.board := by
  intro hf
  have hh := Basin.discovery hf moves (by decide) ticks
  exact (by decide : ¬6*peak (2,0)≤6) hh

end LangtonsAnt.Basin.Gap.Punch
