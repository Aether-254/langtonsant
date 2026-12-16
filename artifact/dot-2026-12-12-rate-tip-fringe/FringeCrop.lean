import FringePath

/-!
# Filling all cells on the outer diagonal without guessing their initial bits
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

/-- A word for the smaller triangle, extended by black along the new
diagonal. The numerical code need not be given in advance. -/
def expand (m w : Nat) := pack (fun p => if p.1+p.2=m then true
    else w.testBit ((triangle (m-1)).idxOf p)) (triangle m)

def code (m : Nat) (s : State) (X Y : Int) := crop (m-1) s X Y

variable {m n j : Nat} {s : State} {X Y : Int}

theorem expand_bound (m w : Nat) : expand m w<2^area m := by
  rw [←length_triangle]
  exact pack_lt _ _

theorem code_bound : code m s X Y<2^area (m-1) := pack_limit

theorem pixel_read (m w : Nat) (p : Point)
    (hx : p.1<0) (hy : 0≤p.2) (hc : p.2-p.1≤↑m) :
    pixel m (expand m w) p =
      if p.2-p.1=↑m then true
      else w.testBit ((triangle (m-1)).idxOf ((-p.1).toNat,p.2.toNat)) := by
  rw [pixel,ite_eq_left (And.intro hx (And.intro hy hc)),expand,
    read_pack _ (inside (by omega) (by omega))]
  dsimp only
  split <;> split <;> first | rfl | omega

theorem exact_inside (h : Interval m false s X Y) (p : Point) (hc : p.2-p.1<↑m) :
    pixel m (expand m (code m s X Y)) p=s.board (X+p.1,Y+p.2) := by
  by_cases he : p.1<0 ∧ 0≤p.2
  · rw [pixel_read _ _ p he.1 he.2 (by omega),ite_eq_right (by omega)]
    unfold code crop
    rw [read_pack _ (inside (by omega) (by omega))]
    simp only [slice]
    rw [show X-↑(-p.1).toNat=X+p.1 by omega,show Y+↑p.2.toNat=Y+p.2 by omega]
  rw [pixel,ite_eq_right (by omega)]
  exact (outside h _ (by dsimp only;omega)).symm

/-- The cropped board need only agree initially at positions actually
queried in this trail. The outer diagonal is covered by the forced color
on the first interval, and is never needed again. -/
theorem exact_query (p : Trail m false s X Y n) (hj : j<delay m*n) :
    pixel m (expand m (code m s X Y))
      ((run s j).pos.1-X,(run s j).pos.2-Y)=s.board (run s j).pos := by
  have hn : 0<n := Nat.pos_of_ne_zero (by intro e;rw [e,Nat.mul_zero] at hj;omega)
  have h := first p hn
  by_cases he : (run s j).pos.2-(run s j).pos.1<Y-X+↑m
  · rw [exact_inside h _ (by dsimp only;omega)]
    exact congrArg s.board (Prod.ext (by dsimp only;omega) (by dsimp only;omega))
  have hv := query p j hj
  have hq : j<delay m := Nat.lt_of_not_ge (fun ha => he (strict_later p ha hj))
  have hi := h.inside j hq
  by_cases hu : (run s j).pos.1<X
  · rw [pixel_read _ _ _ (by dsimp only;omega) (by dsimp only;omega) (by dsimp only;omega),
      ite_eq_left (by dsimp only;omega)]
    exact (first_black h hq (by unfold u v;omega) (by unfold u;omega)).symm
  rw [pixel,ite_eq_right (by dsimp only;omega)]
  exact (outside h _ (by omega)).symm

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.expand_bound
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.code_bound
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.pixel_read
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.exact_inside
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.exact_query
