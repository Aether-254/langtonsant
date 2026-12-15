import StrideScan

/-!
# Joining the bounded reductions

Each join checks the current sample budget. A single child is
accepted only when the tape already knows the queried bit.
-/

namespace LangtonsAnt.RangePower.Root.Stride

structure Row (n : Nat) (W : List Nat) (t : Tape) : Prop where
  valid : scan n W t=true

variable {n : Nat} {W : List Nat} {t : Tape}

private theorem both_check {f : Bool → Bool} (t : Tape)
    (h₀ : f false=true) (h₁ : f true=true) : t.check f=true := by
  simp only [Tape.check]
  split
  · cases t.black.testBit (Tape.pair t.x t.y) <;> assumption
  · rw [Bool.and_eq_true];exact ⟨h₀,h₁⟩

private theorem forced_check {f : Bool → Bool} (t : Tape)
    (h : t.known.testBit (Tape.pair t.x t.y)=true)
    (h₀ : f (t.black.testBit (Tape.pair t.x t.y))=true) : t.check f=true := by
  simpa only [Tape.check,h,↓reduceIte] using h₀

theorem Row.both (h : (56-(n+1))/4+1<5*(update (n+1) W t).length)
    (h₀ : Row n (update (n+1) W t) (t.advance false))
    (h₁ : Row n (update (n+1) W t) (t.advance true)) :
    Row (n+1) W t := by
  constructor
  simp only [scan,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact Or.inr ⟨h,both_check _ h₀.valid h₁.valid⟩

theorem Row.forced (h : (56-(n+1))/4+1<5*(update (n+1) W t).length ∧
    t.known.testBit (Tape.pair t.x t.y)=true)
    (h₀ : Row n (update (n+1) W t)
      (t.advance (t.black.testBit (Tape.pair t.x t.y)))) :
    Row (n+1) W t := by
  constructor
  simp only [scan,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact Or.inr ⟨h.1,forced_check _ h.2 h₀.valid⟩

end LangtonsAnt.RangePower.Root.Stride
