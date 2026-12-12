import LangtonsAnt

/-! Bit encoding of an entire east half-strip of span 10. -/

namespace LangtonsAnt.WidthTen

def CellMask (X B : Int) (a : Board) (b : Nat) : Prop :=
  ∀ p : Point, X ≤ p.1 → B ≤ weight p → weight p ≤ B+10 →
    a p = b.testBit (11*(p.1-X).toNat + (weight p-B).toNat)

theorem CellMask.west {X B : Int} {a : Board} {b : Nat} {p : Point}
    (hb : CellMask X B a b) (hp : p.1 < X) : CellMask X B (flip a p) b := by
  intro q hq hlo hhi
  rw [flip_other _ (show q ≠ p by intro e; subst q; omega), hb q hq hlo hhi]

theorem CellMask.flip_at {X B : Int} {a : Board} {b : Nat} {p : Point}
    (hb : CellMask X B a b) (hx : X ≤ p.1) (hl : B ≤ weight p) (hu : weight p ≤ B+10) :
    CellMask X B (flip a p) (b ^^^ 2^(11*(p.1-X).toNat + (weight p-B).toNat)) := by
  intro q hq hlo hhi
  rw [Nat.testBit_xor, Nat.testBit_two_pow, ← hb q hq hlo hhi]
  by_cases he : q = p
  · subst q
    simp
  · have hn : 11*(p.1-X).toNat + (weight p-B).toNat ≠
        11*(q.1-X).toNat + (weight q-B).toNat := by
      intro h
      apply he
      unfold weight at *
      apply Prod.ext <;> omega
    simp [flip_other _ he, hn]

theorem CellMask.shift {X B Y : Int} {a : Board} {b : Nat}
    (hb : CellMask X B a b) (h : X ≤ Y) :
    CellMask Y B a (b >>> (11*(Y-X).toNat)) := by
  intro q hq hlo hhi
  rw [Nat.testBit_shiftRight, hb q (by omega) hlo hhi]
  congr 1
  omega

end LangtonsAnt.WidthTen
