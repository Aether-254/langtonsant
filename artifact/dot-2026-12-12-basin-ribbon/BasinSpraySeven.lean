import BasinSprayTokens
import BasinLoans

/-! A seventh charge requires the separate two-column certificate. -/
namespace LangtonsAnt.Basin.Spray

variable {s : State} {N r : Nat} {X : Int} {L D : List Point}

theorem neighbors (tab : Ribbon.Checked) (hs : s.pos.1<X)
    (hh : First s (X+9) r) (hr : r≤N) (hL : Covers s N L)
    (ht : ¬Taint s X r) :
    6≤bill L X ∧ (7≤bill L X ∨ 8≤bill L (X+1)) :=
  tab.near (s:=Erased s X) hs (clean s X) (untouched_end hh ht) (shortened hr hh ht hL)

theorem seven_charge (tab : Ribbon.Checked) (hs : s.pos.1<X)
    (he : X+9≤(run s N).pos.1) (hL : Covers s N L) (hD : Drawn s N D) :
    6≤bill (tokens L D 5) X ∧
      (7≤bill (tokens L D 5) X ∨ 8≤bill (tokens L D 5) (X+1)) := by
  rw [token_bill,token_bill]
  obtain ⟨r,hr,hh⟩ := crossing (by omega : s.pos.1<X+9) he
  by_cases h : Taint s X r
  · have := pays hD hr h
    have := two hs he hL
    omega
  · have := neighbors tab hs hh hr hL h
    omega

theorem seven_footprint (tab : Ribbon.Checked) (hL : Covers s N L) (hD : Drawn s N D) :
    7*((run s N).pos.1-s.pos.1-9).toNat≤L.length+45*D.length := by
  rw [←token_size L D 5]
  apply advance _ (s.pos.1+1)
  intro c hc hc'
  exact seven_charge tab (by omega) (by omega) hL hD

end LangtonsAnt.Basin.Spray
