import SummitForcing
import ArcCertified
import CoveFinal

namespace LangtonsAnt.Oblique
open Tilt

open Twelve.Energy.Cove.Certified in
theorem Cove.checked : Cove.Valid :=
  ⟨size,budget,rows,target,allRows,initial⟩

variable {s : State} {a b W T P : Nat} {L : Int} {w : Nat → Bool}

theorem Tube.cove_price (h : Tube s T a b L W) (hb : 0 < b) (hab : b < a)
    (hf : FiniteSupport s.board) :
    16*b + (a-b) ≤ W + Nat.gcd (2*b) (a-b) :=
  Cove.price Cove.checked h hb hab hf

theorem Tube.summit_price (h : Tube s T a b L W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) : Summit.Price a b W :=
  Summit.price Arc.checked Cove.checked h ha hb hn hf

theorem Tube.summit_gap (h : Tube s T a b L W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) : 16*min a b ≤ W :=
  ((h.summit_price ha hb hn hf).slope ha hb hn).1

theorem Tube.summit_away (h : Tube s T a b L W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (he : ¬(b<a ∧ a-b ∣ 2*b)) :
    32*min a b + delta a b ≤ 2*W :=
  (h.summit_price ha hb hn hf).away hn he

theorem Tube.summit_equality (h : Tube s T a b L W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (hw : W ≤ 16*min a b) :
    b<a ∧ W=16*b ∧ a-b ∣ 2*b ∧ ∀ N, Summit.Chord s a b L N := by
  obtain ⟨he,hW,hc⟩ := (h.summit_price ha hb hn hf).equality hn hw
  subst W
  exact ⟨he,rfl,hc,Summit.Cut.chord (Cove.Valid.cut Cove.checked) h hb he hf⟩

theorem Tube.collapse_below_summit (h : Tube s T a b L W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : W < 16*min a b) :
    a=b ∧ ∀ j, T ≤ j → L/a ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ L/a + 16 := by
  by_cases he : a=b
  · subst b; exact ⟨rfl,h.diagonal (H:=16) ha (by omega)⟩
  have := h.summit_gap ha hb he hf
  omega

theorem Test.classify_below_summit (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b)
    (hw : W < 16*min a b) : Test.classify (Test.tube a b W) (Test.tubeCap a b W) = true := by
  apply (Test.tube_classify_iff ha hb W).mpr
  rintro s hf ⟨T,L,h⟩
  exact (hn (h.collapse_below_summit ha hb hf hw).1).elim

/-- The single classifier in Bastion's threshold reduction. We rule out
the strip, without constructing or running the finite classifier. -/
theorem Test.bastion_117 :
    Test.classify (Test.tube 9 8 117) (Test.tubeCap 9 8 117) = true :=
  Test.classify_below_summit (by decide) (by decide) (by decide) (by decide)

theorem no_bastion_tube (hf : FiniteSupport s.board) (hw : W < 128) :
    ¬Tube s T 9 8 L W := by
  intro h
  exact (Nat.not_le.mpr hw) (h.summit_gap (by decide) (by decide) (by decide) hf)

theorem consistent_summit_price
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → L ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ L + W) :
    Summit.Price a b W :=
  (tube_of_linear_word hc hv hs).summit_price ha hb hn (wordRealization_finite P w)

theorem consistent_summit_gap
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → L ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ L + W) :
    16*min a b ≤ W :=
  ((consistent_summit_price ha hb hn hc hv hs).slope ha hb hn).1

end LangtonsAnt.Oblique
