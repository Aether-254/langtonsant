import BookClock

/-!
# Joining closed discovery subtrees

All joins check what the next tape bit means. A fresh site
must satisfy the clock for the prefix just completed; both
possible colors are checked before increasing the discovery count.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook

structure Row (r k c : Nat) (t : Tape) : Prop where
  valid : scan r k c t=true

variable {r k c : Nat} {t : Tape}

theorem Row.forced (h : lit t=true) (hs : Row r k c (t.advance (shade t))) :
    Row (r+1) k c t := by
  constructor
  rw [scan,ite_eq_left h]
  exact hs.valid

theorem Row.both (h : lit t=false ∧ 55-(r+1)≤fee k c)
    (h₀ : Row r (k+1) c (t.advance false)) (h₁ : Row r (k+1) (c+1) (t.advance true)) :
    Row (r+1) k c t := by
  constructor
  rw [scan,ite_eq_right (by rw [h.1];decide)]
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨h.2,Or.inr ⟨h₀.valid,h₁.valid⟩⟩

end LangtonsAnt.RangePower.Root.TraceBook
