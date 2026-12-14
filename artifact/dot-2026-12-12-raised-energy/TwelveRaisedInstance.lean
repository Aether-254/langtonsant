import TwelveRaisedWindow
import TwelveRaisedFinal

/-!
The generated padded control extends the ordinary energy-17 table by
4,831 rows.  Its first 871 rows admit the excursion through height 14
over the original cut.  No search code is a proof dependency.
-/
namespace LangtonsAnt.Twelve.Energy.Raised.Certified
open DiagonalStrip EastExcursionReplay

theorem padded17 : Padded17 := by
  obtain ⟨h₁,h₂,hq,hz,ht⟩ := initial
  exact ⟨size,budget,extras,rows,target,padded,Nat.lt_of_lt_of_le h₁ h₂,h₁,hq,hz,ht⟩

/-- Aligned distance-17 passage with two levels of slack at the first
    column and one level strictly east of that column. -/
theorem embedded_before {s : State} {X B : Int} {N : Nat}
    (hwest : s.pos.1 < X-4) (fresh : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (axis : (B+1)%2=axisParity s)
    (floor : ∀ i, i≤N → X-5 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+17 →
      B ≤ weight (run s i).pos)
    (cap : ∀ i, i≤N → (run s i).pos.1=X → weight (run s i).pos ≤ B+14)
    (roof : ∀ i, i≤N → X < (run s i).pos.1 → (run s i).pos.1 ≤ X+17 →
      weight (run s i).pos ≤ B+13)
    (reach : X+17 ≤ (run s N).pos.1) :
    ∃ j, j ≤ N ∧ Subband.Embedded 13 B (run s j) :=
  window padded17 hwest fresh axis floor cap roof reach

#print axioms padded17
#print axioms embedded_before

end LangtonsAnt.Twelve.Energy.Raised.Certified

