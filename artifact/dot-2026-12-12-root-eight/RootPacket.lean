import RootCredit

/-!
# Composing independently checked descendants

The two introduction rules require no specification of a cut or its
generator. The kernel checks both the credit transitions and the exact
child tape arguments, and the forced rule also checks the known bit.
-/

namespace LangtonsAnt.RangePower.Root

structure Ready (a b K m v r : Nat) (t : Tape) : Prop where
  valid : certify a b K m v r t=true

variable {a b K m v r : Nat} {t : Tape}

theorem Ready.both (h : t.hit ≤ r ∧ v+a*t.hit-b ≤ K)
    (h₀ : Ready a b K m (v+a*t.hit-b) (r-t.hit) (t.advance false))
    (h₁ : Ready a b K m (v+a*t.hit-b) (r-t.hit) (t.advance true)) :
    Ready a b K (m+1) v r t := by
  constructor
  rw [certify,Bool.or_eq_true]
  right
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨h,?_⟩
  simp only [Tape.check]
  split
  next =>
    cases t.black.testBit (Tape.pair t.x t.y)
    · exact h₀.valid
    · exact h₁.valid
  next => rw [Bool.and_eq_true];exact ⟨h₀.valid,h₁.valid⟩

theorem Ready.forced (h : t.hit ≤ r ∧ v+a*t.hit-b ≤ K ∧
      t.known.testBit (Tape.pair t.x t.y)=true)
    (h₀ : Ready a b K m (v+a*t.hit-b) (r-t.hit)
      (t.advance (t.black.testBit (Tape.pair t.x t.y)))) :
    Ready a b K (m+1) v r t := by
  constructor
  rw [certify,Bool.or_eq_true]
  right
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨h.1,h.2.1⟩,?_⟩
  simpa only [Tape.check,h.2.2,↓reduceIte] using h₀.valid

end LangtonsAnt.RangePower.Root
