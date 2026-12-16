import ArcReplay
import BrinkPassage

namespace LangtonsAnt.Twelve.Energy.Arc
open DiagonalStrip

variable {s : State} {X B : Int} {n k : Nat} {rows : Nat → Item} {target : Hints}

theorem Closed.guide (hr : Closed n k rows target)
    (hl : ∀ i, X ≤ (run s i).pos.1 → B ≤ weight (run s i).pos) :
    Brink.Guide true s X B n k rows target := by
  refine ⟨fun _ hi => (hr.row hi).1,?_⟩
  intro D i t a hD h act
  have hp := Lanes.east_mem act.bit
  obtain ⟨hj,hc⟩ := (hr.row h.index).2 _ hp
  have g : Safe true s D B (rows i).q := by
    intro j
    simp only [blocked,ite_true]
    rintro ⟨hx,hlo|hhi⟩
    · have := hl j (by omega)
      omega
    · have := h.region.high j (by omega) (.inr (by omega))
      omega
  have past : Brink.Past D s (D+1) B t := by
    intro j hj hx
    have h := h.frame.guard j (by omega) (by omega)
    exact ⟨h.1,fun _ => h.2 hx⟩
  have hn := no_retry g (fun p hp => h.frame.fresh p (by omega)) past act.xpos act.dir act.tape
  exact ⟨hj,(Bool.or_eq_true_iff.mp hc).resolve_right hn⟩

theorem Closed.embedded (hr : Closed n k rows target)
    (hn : 0 < n) (hz : (rows 0).z=0) (hw : (rows 0).top.testBit 0=true)
    (hwest : s.pos.1 < X-4) (fresh : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (axis : (B+1)%2=axisParity s) (g : Brink.Boundary true s X B (rows 0).q)
    (hl : ∀ i, X ≤ (run s i).pos.1 → B ≤ weight (run s i).pos)
    (he : EscapesEast s) : ∃ j, Subband.Embedded 13 B (run s j) :=
  (hr.guide hl).embedded hn hz hw hwest fresh axis g he

#print axioms Closed.embedded
end LangtonsAnt.Twelve.Energy.Arc
