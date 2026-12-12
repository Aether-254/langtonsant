import TwelveEnergyPassage
import TwelveEnergyFinal

/-!
# A kernel-certified passage at distance 17

The hypotheses constrain only a finite time prefix in the observed
horizontal slab. They do not require perpetual band confinement, or
a prior eastern-escape hypothesis.
-/
namespace LangtonsAnt.Twelve.Energy.Certified

theorem embedded_before {s : State} {X B : Int} {N : Nat}
    (hwest : s.pos.1 < X-4) (fresh : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (axis : (B+1)%2=axisParity s)
    (band : ∀ i, i≤N → X-5 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+17 →
      B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+12)
    (reach : X+17 ≤ (run s N).pos.1) :
    ∃ j, j ≤ N ∧ Subband.Embedded 13 B (run s j) := by
  obtain ⟨hn,hq,hz,hw⟩ := initial
  have h : Rated size budget rows target := allRows
  exact h.embedded_before hn hz hw hwest fresh axis
    (fun i hi hx hx' => band i hi hx (by rw [hq] at hx';exact hx'))
    (by rw [hq];exact reach)

#print axioms embedded_before

end LangtonsAnt.Twelve.Energy.Certified

