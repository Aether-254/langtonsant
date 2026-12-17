import BasinLagoonMeter

/-!
# Why an upper peak tests x+1 rather than x−1

On the upper wall the quarter turn translates x by −r. Two
ranks inside it instead translates x by −r+2. The one-unit
test thus changes sign in the original coordinates.
-/
namespace LangtonsAnt.Basin.Lagoon
open Grid Gulf Pier Jetty Buoy Quay Marina Delta Estuary

variable {s : State} {q : Bool} {r x y X : Int} {P k n i j b : Nat} {l : List Int}

theorem turn_matching (s : State) (q : Bool) (P : Nat) (a : 0<k) (r : Int) :
    matching (rotateState (Grid.roll q) s) (!q) P k (-r) 1 =
    matching s q P k r (-1) := by
  unfold matching
  rw [show -r+2*1= -(r+2*(-1)) by omega,turn_phases,Int.sub_zero]
  apply List.filter_congr
  intro i hi
  have v := (low.mp hi).2
  unfold rank height at v
  apply Bool.eq_iff_iff.mpr
  rw [uses,uses,decide_eq_true_eq,decide_eq_true_eq,turn_columns,rotate_run]
  simp only [rotateState,(Gulf.turned _ q).1]
  rw [show -sign q (run s i).pos.2-1=(run s i).pos.1-(-1)-r by omega]
  exact normalized (residues s q P a r) _ _

theorem upper (h : March s q P k) (f : FiniteSupport s.board)
    (e : ∀ i, i<P → rank s q i≤r) : Charge s q P k r (-1) := by
  obtain ⟨X,_,c⟩ := DiagonalStrip.fresh_east_cut (finiteSupport_rotate f (Grid.roll q))
  have m (i : Nat) (hi : i<P) : -r≤rank (rotateState (Grid.roll q) s) (!q) i := by
    rw [rank_turned]
    have := e i hi
    omega
  have p := lower h.turned (X:=X) c m
  unfold Charge at p
  rw [turn_phases,Int.sub_zero,turn_columns,turn_starts (residues s q P h.speed r),
    List.length_map,turn_matching _ _ _ h.speed] at p
  exact p

end LangtonsAnt.Basin.Lagoon
