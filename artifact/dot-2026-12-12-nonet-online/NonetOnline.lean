import CutSearch
import NonetCapture

namespace LangtonsAnt.FreshPieces.CutSearch
open EastExcursionReplay

def seekNonet (s : FiniteState) (r : Direction) (fuel : Nat) : Option Nat :=
  seek 27 9 s r fuel

theorem nonet_seek_sound (s : FiniteState) (r : Direction) (fuel j : Nat)
    (h : seekNonet s r fuel=some j) :
    (∃ T, StandardHighwayFrom s.toState T (rotatePoint (inverseRotation r) (2,2))) ∨
    (∃ T, StandardHighwayFrom s.toState T (rotatePoint (inverseRotation r) (2,-2))) := by
  have hh := ((seek_exact 27 9 s r fuel j).1 h).2.1
  obtain ⟨⟨hx,hf⟩,hc⟩ := (queryWith_exact 27 9 s r j).1 hh
  exact Nonet.rotated_sparse_cut r hx hf (by omega) hc

theorem nonet_seek_complete (s : FiniteState) (r : Direction) (X : Int) (fuel : Nat)
    (hx : (rotateState r s.toState).pos.1<X)
    (hf : ∀ p : Point, X≤p.1 → (rotateState r s.toState).board p=false)
    (hr : X+27≤(run (rotateState r s.toState) fuel).pos.1)
    (hc : (eastEntries X (rotateState r s.toState) fuel).length≤9) :
    ∃ j, seekNonet s r fuel=some j := seek_complete 27 9 s r X fuel hx hf hr hc

#print axioms nonet_seek_sound
#print axioms nonet_seek_complete

end LangtonsAnt.FreshPieces.CutSearch
