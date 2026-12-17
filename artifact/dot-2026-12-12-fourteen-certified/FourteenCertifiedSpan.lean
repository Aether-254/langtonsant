import FourteenTableFinal
import FourteenClosure
import FourteenWindowRate

/-!
# Discharging the width-fourteen table hypothesis

Every premise below is about the original board and trajectory.
No certificate, escape or period is assumed. Span fifteen means
sixteen consecutive integer levels in either diagonal projection;
an eventual strip is still a hypothesis, not a claim about all
finite boards. The narrower local trigger needs no finite support.
-/
namespace LangtonsAnt.Fourteen.Certified
open DiagonalStrip Subband.ProjectedControl

variable {s : State} {B X : Int} {T N W : Nat}

theorem localCapture : LocalCapture 32 :=
  Control.localCapture Table.Witness.control32

theorem span_fifteen : SpanSound 15 :=
  Control.span_fifteen Table.Witness.control32

theorem captured_fifteen (hf : FiniteSupport s.board)
    (hs : CapturedAtWidth 15 s) : EventuallyStandard s :=
  Control.captured_fifteen Table.Witness.control32 hf hs

theorem captured (h : W≤15) (hf : FiniteSupport s.board)
    (hs : CapturedAtWidth W s) : EventuallyStandard s := by
  obtain ⟨a,L,M,g⟩ := hs
  apply captured_fifteen hf
  refine ⟨a,L,M,fun i hi => ?_⟩
  have e := g i hi
  omega

/-- Mathematical value of the finite predicate, not a brute-force
enumeration of its astronomical candidate list. -/
theorem classification (W : Nat) (h : W≤15) : classifyWidth W = true :=
  (classifyWidth_iff W).mpr (fun _ hf hs => captured h hf hs)

/-- Capture at any span in [10,15] is equivalent to standardness. -/
theorem standard_iff (hf : FiniteSupport s.board) (lo : 10≤W) (hi : W≤15) :
    EventuallyStandard s ↔ OrientedSpan W s := by
  refine ⟨standard_oriented_span lo,?_⟩
  rintro ⟨r,L,M,g⟩
  apply span_fifteen.oriented hf
  refine ⟨r,L,M,fun i hi' => ?_⟩
  have e := g i hi'
  omega

theorem conjecture_iff :
    HighwayConjecture ↔ ∀ u : State, FiniteSupport u.board → OrientedSpan 15 u :=
  ⟨fun h u hf => (standard_iff (W:=15) hf (by decide) (Nat.le_refl 15)).mp (h u hf),
   fun h u hf => span_fifteen.oriented hf (h u hf)⟩

/-- Local passage at the 36 odd guard levels; no band assumption
is made farther west or outside the guarded levels. -/
theorem passage (hw : lambda s.pos < 2*X-B-6)
    (fresh : ∀ p, 2*X-B-6 ≤ lambda p → B≤weight p → weight p≤B+14 → s.board p=false)
    (ha : (B+1)%2=axisParity s)
    (hg : ∀ i≤N, ∀ j : Nat, j<36 →
      lambda (run s i).pos=2*X-B-7+2*(j:Int) →
      B≤weight (run s i).pos ∧ weight (run s i).pos≤B+14)
    (far : 2*(X+32)-B ≤ lambda (run s N).pos) :
    EventuallyStandard s :=
  Window.capture32 Table.Witness.control32 hw fresh ha hg far

/-- A necessary obstruction in the next even span, not its closure. -/
theorem rim_price (ns : ¬EventuallyStandard s)
    (hf : FiniteSupport s.board) (ha : (B+1)%2=axisParity s)
    (band : ∀ i≥T, B≤weight (run s i).pos ∧ weight (run s i).pos≤B+16) :
    ∃ A : Int, ∀ L : Int, A≤L → ∀ n N : Nat, T≤n → n≤N → ∀ ps : List Point,
      (∀ p : Point, L≤p.1 → p.1<(run s n).pos.1 →
        (weight p=B ∨ weight p=B+16) → (run s N).board p=true → p ∈ ps) →
      (run s n).pos.1 < L+44+18*(ps.length:Int) :=
  Window.tariff32 Table.Witness.control32 ns hf ha band

#print axioms localCapture
#print axioms span_fifteen
#print axioms captured_fifteen
#print axioms captured
#print axioms classification
#print axioms standard_iff
#print axioms conjecture_iff
#print axioms passage
#print axioms rim_price

end LangtonsAnt.Fourteen.Certified
