import BasinCisternSix

/-!
# Six distinct phase charges for a cyclic dimer

The half-open two-column projection is injective even when k=2.
The upper wall reverses the sign and the rank, with residue label
shifted by the wall rank. No quotient of points is used in the
argument forcing a hub revisit.
-/
namespace LangtonsAnt.Basin.Cistern
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Dock

open Delta Estuary Strand
variable {s : State} {q : Bool} {x y r c X d : Int} {i j n P k m : Nat} {l : List Int}

theorem lower (h : March s q P k) (hc : Clear s X)
    (e : ∀ i, i<P → r≤rank s q i) (a : 2≤k)
    (u : Twin k (columns s q P k r) c) :
    6≤(Strand.bill s q P k r 1 c 2).length := by
  obtain ⟨x,v,g⟩ := Dock.line h hc (h.floor e) u
  exact Strand.projected h a v (six g)

theorem upper (h : March s q P k) (f : FiniteSupport s.board)
    (e : ∀ i, i<P → rank s q i≤r) (a : 2≤k)
    (u : Twin k (columns s q P k r) c) :
    6≤(Strand.bill s q P k r (-1) c 2).length := by
  obtain ⟨X,_,w⟩ := DiagonalStrip.fresh_east_cut (finiteSupport_rotate f (Grid.roll q))
  have z (i : Nat) (hi : i<P) : -r≤rank (rotateState (Grid.roll q) s) (!q) i := by
    rw [rank_turned]
    have := e i hi
    omega
  have t : Twin k (columns (rotateState (Grid.roll q) s) (!q) P k (-r)) (c-r) := by
    rw [turn_columns]
    exact u.turn (residues s q P h.speed r) r
  rw [←shift_bill]
  exact lower h.turned (X:=X) w z a t

end LangtonsAnt.Basin.Cistern
