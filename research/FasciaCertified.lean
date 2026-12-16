import FasciaBounds
import FasciaFinal
import FasciaDarkFinal
import CertifiedWidthTen
import MirrorDictFinal

/-!
No roster, timing or search hypothesis is exported here. The data
certificates are checked by kernel reduction on the original tables.
Widths are endpoint differences, not numbers of transverse levels.
-/
namespace LangtonsAnt.Oblique

variable {a b W T : Nat} {B : Int} {s : State}

theorem Tube.fascia_bounds (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) : Fascia.Bounds a b W :=
  ⟨fun hab => Fascia.price WidthTen.GeneratedDict.checkedRoster WidthTen.Certified.timedRoster
      Fascia.East.safe h ha hab hf,
   fun hba => Fascia.Dark.price (Wall.timed_of_chunks (by decide) Mirror.Verified.allChunks)
      Fascia.Dark.South.safe Mirror.Verified.checkedTable h hb hba hf,
   h.gap_price ha hb hn hf⟩

theorem Tube.fascia_gap (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) : 248*min a b ≤ 17*W :=
  ((h.fascia_bounds ha hb hn hf).gap hn).1

theorem Tube.fascia_equality (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (hw : 17*W ≤ 248*min a b) :
    ∃ m, a = 19*m ∧ b = 17*m ∧ W = 248*m :=
  ((h.fascia_bounds ha hb hn hf).gap hn).2 hw

theorem Tube.fascia_shallow (h : Tube s T a b B W) (ha : 0 < a) (hab : a < b)
    (hf : FiniteSupport s.board) :
    44*a ≤ 3*W ∧ (3*W ≤ 44*a → ∃ m, a = 6*m ∧ b = 7*m ∧ W = 88*m) := by
  have hs := (h.fascia_bounds ha (by omega) (by omega) hf).shallow hab
  exact ⟨hs.1,hs.2.2⟩

theorem Tube.fascia_next (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (h19 : 17*a ≠ 19*b) :
    117*min a b ≤ 8*W ∧ (8*W ≤ 117*min a b → ∃ m, a=9*m ∧ b=8*m ∧ W=117*m) :=
  (h.fascia_bounds ha hb hn hf).next hn h19

theorem Tube.fascia_two_rays (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (hw : 3*W < 44*min a b) :
    (∃ m, a=19*m ∧ b=17*m ∧ 248*m ≤ W) ∨ (∃ m, a=9*m ∧ b=8*m ∧ 117*m ≤ W) :=
  (h.fascia_bounds ha hb hn hf).short hn hw

theorem Tube.fascia_spectrum (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (hw : 3*W ≤ 44*min a b) :
    Fascia.Short a b W ∨ Fascia.Rim a b W ∨ (∃ m, a=6*m ∧ b=7*m ∧ W=88*m) :=
  (h.fascia_bounds ha hb hn hf).spectrum hn hw

theorem Tube.fascia_sectors (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (hw : W ≤ 15*min a b) :
    (a < b → a ≤ 8*(b-a) ∧ 4*(b-a) ≤ a) ∧
    (b < a → b ≤ 12*(a-b) ∧ 5*(a-b) ≤ b) :=
  (h.fascia_bounds ha hb hn hf).sectors hn hw

theorem Tube.collapse_fascia (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : 17*W < 248*min a b) : a = b := by
  by_cases hn : a = b
  · exact hn
  have := h.fascia_gap ha hb hn hf
  omega

theorem Tube.collapse_crown_threshold (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : 2*W ≤ 29*min a b) : a = b :=
  h.collapse_fascia ha hb hf (by omega)

theorem Test.classify_below_fascia (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b)
    (hw : 17*W < 248*min a b) :
    Test.classify (Test.tube a b W) (Test.tubeCap a b W) = true := by
  apply (Test.tube_classify_iff ha hb W).mpr
  rintro s hf ⟨T,B,h⟩
  exact (hn (h.collapse_fascia ha hb hf hw)).elim

theorem consistent_fascia_bounds {P : Nat} {w : Nat → Bool}
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → B ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ B + W) :
    Fascia.Bounds a b W :=
  (tube_of_linear_word hc hv hs).fascia_bounds ha hb hn (wordRealization_finite P w)

theorem consistent_fascia_gap {P : Nat} {w : Nat → Bool}
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → B ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ B + W) :
    248*min a b ≤ 17*W :=
  ((consistent_fascia_bounds ha hb hn hc hv hs).gap hn).1

end LangtonsAnt.Oblique
