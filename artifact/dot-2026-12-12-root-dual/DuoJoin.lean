import DuoScan

/-!
# Sharding both the pending and the committed scan

Joins verify every assertion and either both children or the forced
one. The pending mode must also validate the committed scan from
the current point, with exactly the same time, grade and tape.
-/

namespace LangtonsAnt.RangePower.Root.Duo

structure Row (m T V r X Y : Nat) (t : Tape) : Prop where
  valid : scan m T V r X Y t=true

structure OpenRow (m T V r : Nat) (t : Tape) : Prop where
  valid : seek m T V r t=true

variable {m T V r X Y : Nat} {t : Tape}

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

theorem Row.both (h : (decide (V+mark X Y t=V) ||
      pass (T+1) (V+mark X Y t) (fee X Y) (update T V r))=true)
    (h₀ : Row m (T+1) (V+mark X Y t) (update T V r) X Y (t.advance false))
    (h₁ : Row m (T+1) (V+mark X Y t) (update T V r) X Y (t.advance true)) :
    Row (m+1) T V r X Y t := by
  constructor
  rw [scan,Bool.or_eq_true]
  right
  rw [Bool.and_eq_true]
  exact ⟨h,both_check _ h₀.valid h₁.valid⟩

theorem Row.forced (h : (decide (V+mark X Y t=V) ||
      pass (T+1) (V+mark X Y t) (fee X Y) (update T V r))=true ∧
      t.known.testBit (Tape.pair t.x t.y)=true)
    (h₀ : Row m (T+1) (V+mark X Y t) (update T V r) X Y
      (t.advance (t.black.testBit (Tape.pair t.x t.y)))) :
    Row (m+1) T V r X Y t := by
  constructor
  rw [scan,Bool.or_eq_true]
  right
  rw [Bool.and_eq_true]
  exact ⟨h.1,forced_check _ h.2 h₀.valid⟩

theorem OpenRow.both (h : pass (T+1) (V+t.hit) 60 (update T V r)=true)
    (ha : Row (m+1) T V r t.x t.y t)
    (h₀ : OpenRow m (T+1) (V+t.hit) (update T V r) (t.advance false))
    (h₁ : OpenRow m (T+1) (V+t.hit) (update T V r) (t.advance true)) :
    OpenRow (m+1) T V r t := by
  constructor
  simp only [seek,Bool.and_eq_true,Bool.or_eq_true]
  exact ⟨ha.valid,h,Or.inr (both_check _ h₀.valid h₁.valid)⟩

theorem OpenRow.forced (h : pass (T+1) (V+t.hit) 60 (update T V r)=true ∧
      t.known.testBit (Tape.pair t.x t.y)=true)
    (ha : Row (m+1) T V r t.x t.y t)
    (h₀ : OpenRow m (T+1) (V+t.hit) (update T V r)
      (t.advance (t.black.testBit (Tape.pair t.x t.y)))) :
    OpenRow (m+1) T V r t := by
  constructor
  simp only [seek,Bool.and_eq_true,Bool.or_eq_true]
  exact ⟨ha.valid,h.1,Or.inr (forced_check _ h.2 h₀.valid)⟩

theorem OpenRow.end_step (h : pass (T+1) (V+t.hit) 60 (update T V r)=true ∧
      24*(V+t.hit)≤5*(T+1)) (ha : Row (m+1) T V r t.x t.y t) :
    OpenRow (m+1) T V r t := by
  constructor
  simp only [seek,Bool.and_eq_true,Bool.or_eq_true]
  exact ⟨ha.valid,h.1,Or.inl (decide_eq_true h.2)⟩

end LangtonsAnt.RangePower.Root.Duo
