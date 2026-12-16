import ArcPassage
import SummitPrice
import RampGeometry

namespace LangtonsAnt.Oblique.Arc
open Twelve.Energy.Arc Tilt

def Valid : Prop :=
  ∃ n k rows target, Closed n k rows target ∧ 0 < n ∧ (rows 0).q=8 ∧
    (rows 0).z=0 ∧ (rows 0).top.testBit 0=true

theorem Valid.cut (ht : Valid) : Summit.Cut true 14 := by
  intro s U Y h0 hf ha hl hr he
  simp only [ite_true] at hl hr
  obtain ⟨_,_,rows,_,hcheck,hn,hq,hz,hw⟩ := ht
  let X := U+6
  have hx : X=U+6 := rfl
  have hg : Twelve.Energy.Brink.Boundary true s X (Y+1) (rows 0).q := by
    apply Brink.boundary (by omega) (fun p hp => hf p (by omega)) ha
    · exact fun i h _ => hl i (by omega)
    · exact fun i _ h => hr i (by have := h.resolve_left (by decide);omega)
  have hlow (i : Nat) (hi : X ≤ (run s i).pos.1) : Y+1 ≤ weight (run s i).pos := by
    exact Ramp.floor (o:=false) (X:=U+2) ha
      (show s.pos.1 < U+2-2 by omega) (fun p hp => hf p (by
        change U+2-2 ≤ p.1 at hp;omega))
      (fun j hj => hl j (by change U+2-2 ≤ (run s j).pos.1 at hj;omega)) i
      (show U+2-1 ≤ (run s i).pos.1 by omega)
  obtain ⟨j,hj⟩ := hcheck.embedded hn hz hw (by omega)
    (fun p hp => hf p (by omega)) (by omega) hg hlow he
  obtain ⟨t,h⟩ := Subband.embedded_standard hj
  exact ⟨j+t,_,⟨.inl rfl,.inr rfl⟩,WidthTen.standard_of_suffix h⟩

theorem price {s : State} {T a b W : Nat} {L : Int}
    (ht : Valid) (h : Tube s T a b L W) (ha : 0 < a) (hab : a < b)
    (hf : FiniteSupport s.board) :
    16*a + 2*(b-a) ≤ W + Nat.gcd (2*a) (b-a) := by
  have := Summit.Cut.rising (Valid.cut ht) h ha hab hf
  omega

#print axioms Valid.cut
#print axioms price
end LangtonsAnt.Oblique.Arc
