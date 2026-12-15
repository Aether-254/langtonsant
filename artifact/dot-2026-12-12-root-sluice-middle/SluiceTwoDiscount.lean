import SluiceSourceCount

/-!
# Strict improvement over the one-ended denominator for W≥3

The first two widths retain the one-ended denominator. In
particular, a two-transition quiet witness at W=2 certifies that
the extra starting slot cannot simply be discarded.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.TwoWay

variable {W : Nat}

theorem power (hW : 0<W) : 2^((W-1)/2) ≤ (margin W).length :=
  Nat.le_trans (Bridge.binary _ _) (guarantee hW)

theorem rate (hW : 0<W) :
    61*106^((W-1)/2) ≤ 80*47^((W-1)/2)*(margin W).length :=
  Nat.le_trans (Pigment.Orchid.rate true _) (Nat.mul_le_mul_left _ (guarantee hW))

theorem improve (hW : 0<W) : cost W≤denominator W := by
  have hi := power hW
  have hp : 0<2^((W-1)/2) := Nat.pow_pos (by decide)
  have hc := cost_exact W
  omega

theorem strict (hW : 3≤W) : cost W<denominator W := by
  apply (net W).mpr
  have hi : 2^1≤2^((W-1)/2) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_trans hi (power (by omega))

theorem one : cost 1=2 ∧ (margin 1).length=1 := by
  have ht := improve (W:=1) (by decide)
  have hi := Sluice.one
  have hh := cost_positive 1
  have hc := cost_exact 1
  omega

def witness : FiniteState := ⟨[(0,0),(1,0)],(0,0),.south⟩

theorem two_quiet : Lexicon.mark witness.toState 2 2 2=0 := by decide

theorem two : cost 2=3 ∧ denominator 2=3 ∧ (margin 2).length=1 := by
  have ht := improve (W:=2) (by decide)
  have hh := proper (W:=2) (by decide)
  have hb : Lexicon.count 2≤4 := Lexicon.binary _
  have hc := cost_exact 2
  have hp := tally witness.toState (W:=2) (a:=2) (by decide) (by decide) 2
  rw [two_quiet,Nat.zero_add,Nat.one_mul] at hp
  omega

theorem threshold (hW : 0<W) : cost W<denominator W ↔ 3≤W := by
  constructor
  · intro h
    have h₁ := one
    have h₂ := Sluice.one
    have h₃ := two
    by_cases hu : W=1
    · subst W;omega
    by_cases hu : W=2
    · subst W;omega
    omega
  · exact strict

theorem total (W : Nat) :
    cost W+(half W true).length+(margin W).length=Lexicon.count W+2 := by
  have hc := cost_exact W
  have hs := slots W
  omega

theorem discount (hW : 2≤W) :
    cost W+saved W+2^((W-1)/2)≤Lexicon.count W+2 := by
  have hs := estimate hW
  have hp := power (W:=W) (by omega)
  have hc := total W
  omega

end LangtonsAnt.BlackCountBound.Sluice.TwoWay
