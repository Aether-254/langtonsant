import QuietEdgeRamp

/-!
# The toll on any subinterval of a monotone ramp

For a length d interval whose lower endpoint height is u and
higher endpoint height v, exactly d−(v−u) transitions hold.
Each contributes at least u to the idle sum.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankEdge
open Tubes (area)

variable {f g : Nat → Nat} {up : Bool} {a z i j u : Nat}

theorem sub (h : Ramp f up a z) (ha : a≤i) (hi : i≤j) (hz : j≤z) :
    Ramp f up i j := ⟨hi,fun k hk ht => h.2 k (by omega) (by omega)⟩

theorem bounds (h : Ramp f up a z) (ha : a≤i) (hz : i≤z) :
    low up (f a) (f z)≤f i ∧ f i≤high up (f a) (f z) := by
  have hl := (chain (sub h (Nat.le_refl _) ha hz)).1
  have hr := (chain (sub h ha hz (Nat.le_refl _))).1
  cases up <;> simp [low,high] at hl hr ⊢ <;> omega

theorem multiplier (h : ∀ k, a≤k → k<z → u*f k≤g k) :
    u*area f a z≤area g a z := by
  induction z with
  | zero => simp [area]
  | succ z ih =>
    by_cases ha : a≤z
    · rw [last f ha,last g ha,Nat.mul_add]
      exact Nat.add_le_add (ih (fun k hk ht => h _ hk (by omega))) (h z ha (by omega))
    simp [area,show z+1-a=0 by omega]

theorem holds (h : Ramp f up a z) :
    let x := low up (f a) (f z)
    let y := high up (f a) (f z)
    x≤y ∧ y≤x+(z-a) ∧ area (pause f) a z=(z-a)-(y-x) := by
  have := chain h
  dsimp only at *
  omega

theorem toll (h : Ramp f up a z) :
    let x := low up (f a) (f z)
    let y := high up (f a) (f z)
    x*((z-a)-(y-x))≤area (idle f) a z := by
  dsimp only
  rw [←(holds h).2.2]
  exact multiplier (fun k ha hz => Nat.mul_le_mul_right _ (bounds h ha (Nat.le_of_lt hz)).1)

theorem trapezoid (h : Ramp f up a z) :
    let x := low up (f a) (f z)
    let y := high up (f a) (f z)
    y*y+2*(x*((z-a)-(y-x)))≤x*x+area f a z+area f (a+1) (z+1) := by
  have := toll h
  have := chain h
  dsimp only at *
  omega

end LangtonsAnt.BlackCountBound.Sluice.RankEdge
