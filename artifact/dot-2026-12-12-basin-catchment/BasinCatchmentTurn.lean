import BasinCatchmentParity

/-!
# Both signs and both walls

The full case has no starts and uses the direct successor proof,
not a decomposition into a nonexistent list of maximal runs.
Turning the upper wall relabels the starts and preserves the
matching phase list.
-/
namespace LangtonsAnt.Basin.Catchment
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

def Account (s : State) (q : Bool) (P k : Nat) (r d lo : Int) :=
  2*((phases s q P r 0).length + (Lagoon.matching s q P k r d).length+
     (starts k (columns s q P k r)).length) ≤ (phases s q P lo 3).length

theorem lower (h : March s q P k) (hc : Clear s X)
    (e : ∀ i, i<P → r≤rank s q i) : Account s q P k r 1 r := by
  by_cases g : Full k (columns s q P k r)
  · have w := Estuary.lower h hc e
    unfold Estuary.Wall at w
    unfold Account
    rw [w.zero.mpr (.inr g),Nat.add_zero]
    exact paired h (h.floor e)
  exact proper h hc (h.floor e) g

theorem upper (h : March s q P k) (f : FiniteSupport s.board)
    (e : ∀ i, i<P → rank s q i≤r) : Account s q P k r (-1) (r-3) := by
  obtain ⟨X,_,c⟩ := DiagonalStrip.fresh_east_cut (finiteSupport_rotate f (Grid.roll q))
  have m (i : Nat) (hi : i<P) : -r≤rank (rotateState (Grid.roll q) s) (!q) i := by
    rw [rank_turned]
    have := e i hi
    omega
  have p := lower h.turned (X:=X) c m
  unfold Account at p
  rw [turn_phases,Int.sub_zero,turn_columns,turn_starts (residues s q P h.speed r),
    List.length_map,Lagoon.turn_matching _ _ _ h.speed,turn_phases] at p
  exact p

end LangtonsAnt.Basin.Catchment
