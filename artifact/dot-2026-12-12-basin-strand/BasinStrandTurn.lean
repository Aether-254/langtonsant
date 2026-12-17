import BasinStrandProfile

/-!
# Transporting a cyclic peak window under the quarter turn

The block origin shifts by −r, matching the translated wall
labels. The inward two-rank filter changes its offset sign.
-/
namespace LangtonsAnt.Basin.Strand
open Grid Gulf Pier Jetty Buoy Quay Marina Delta Estuary

variable {s : State} {q : Bool} {r c d x y X : Int} {P k m n i j b : Nat} {l : List Int}

theorem Block.relabelled (u : Block k l c m) (r : Int) :
    Block k (l.map (relabel k r)) (c-r) m := by
  intro t a b
  have p := u (t+r) (by omega) (by omega)
  exact List.mem_map.mpr ⟨_,p,by rw [reduced,relabel,show t+r-r=t by omega]⟩

theorem shift_bill (s : State) (q : Bool) (P k : Nat) (r c : Int) (m : Nat) :
    bill (rotateState (Grid.roll q) s) (!q) P k (-r) 1 (c-r) m =
      bill s q P k r (-1) c m := by
  unfold bill
  rw [show -r+2*1= -(r+2*(-1)) by omega,turn_phases,Int.sub_zero]
  apply List.filter_congr
  intro i hi
  have v := (low.mp hi).2
  unfold rank height at v
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,rotate_run]
  simp only [rotateState,(Gulf.turned _ q).1]
  rw [show -sign q (run s i).pos.2-1-(c-r)=(run s i).pos.1-(-1)-c by omega]

theorem upper (h : March s q P k) (f : FiniteSupport s.board)
    (e : ∀ i, i<P → rank s q i≤r) : Profile s q P k r (-1) := by
  obtain ⟨X,_,c⟩ := DiagonalStrip.fresh_east_cut (finiteSupport_rotate f (Grid.roll q))
  have z (i : Nat) (hi : i<P) : -r≤rank (rotateState (Grid.roll q) s) (!q) i := by
    rw [rank_turned]
    have := e i hi
    omega
  have p := lower h.turned (X:=X) c z
  have trans {y : Int} {n : Nat} (u : Block k (columns s q P k r) y n) :
      Block k (columns (rotateState (Grid.roll q) s) (!q) P k (-r)) (y-r) n := by
    rw [turn_columns]
    exact u.relabelled r
  constructor
  · intro x m a w u
    rw [←shift_bill]
    exact p.plain _ _ a w (trans u)
  · intro x m a w u
    rw [←shift_bill]
    apply p.inside _ _ a w
    rw [show x-r-1=x-1-r by omega]
    exact trans u
  intro x u
  rw [←shift_bill]
  exact p.solid _ (trans u)

end LangtonsAnt.Basin.Strand
