import RootProfile

/-!
# Kernel-checked joins for the simultaneous profile scan
-/

namespace LangtonsAnt.RangePower.Root.Profile

structure Row (m T V q : Nat) (t : Tape) : Prop where
  valid : scan m T V q t=true

variable {m T V q : Nat} {t : Tape}

theorem Row.both (h : pass (T+1) (V+t.hit) (grow T V q)=true)
    (h₀ : Row m (T+1) (V+t.hit) (grow T V q) (t.advance false))
    (h₁ : Row m (T+1) (V+t.hit) (grow T V q) (t.advance true)) :
    Row (m+1) T V q t := by
  constructor
  rw [scan,Bool.or_eq_true]
  right
  rw [Bool.and_eq_true]
  refine ⟨h,?_⟩
  simp only [Tape.check]
  split
  next =>
    cases t.black.testBit (Tape.pair t.x t.y)
    · exact h₀.valid
    · exact h₁.valid
  next => rw [Bool.and_eq_true];exact ⟨h₀.valid,h₁.valid⟩

theorem Row.forced (h : pass (T+1) (V+t.hit) (grow T V q)=true ∧
      t.known.testBit (Tape.pair t.x t.y)=true)
    (h₀ : Row m (T+1) (V+t.hit) (grow T V q)
      (t.advance (t.black.testBit (Tape.pair t.x t.y)))) :
    Row (m+1) T V q t := by
  constructor
  rw [scan,Bool.or_eq_true]
  right
  rw [Bool.and_eq_true]
  refine ⟨h.1,?_⟩
  simpa only [Tape.check,h.2,↓reduceIte] using h₀.valid

end LangtonsAnt.RangePower.Root.Profile
