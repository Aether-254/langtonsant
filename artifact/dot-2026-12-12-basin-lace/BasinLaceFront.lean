import BasinLaceCycle


/-!
# A shorter finite-window repayment schedule

Only the columns strictly between the origin and endpoint are
charged in the side bound. Credits for the two sides come from
disjoint projections.
-/
namespace LangtonsAnt.Basin.Lace
open Tier Wing Spray

def side (d : Nat) := work (d-1)
def total (d : Nat) := min 1 d + side d
def fund (L D : List Point) :=
  let g := stamps D
  L ++ g 1 ++ copies (g 3) 2 ++ g 5 ++ g 7 ++ g 12

variable {s : State} {N i j : Nat} {L D : List Point}

theorem side_price (d : Nat) : 8*d≤side d+33 := by
  unfold side work
  omega

theorem total_price (d : Nat) : 8*d≤total d+32 := by
  unfold total side work
  omega

theorem fund_size (L D : List Point) :
    (fund L D).length=L.length+31*D.length := by
  simp only [fund,List.length_append,copies_size,stamp_size]
  omega

theorem Checked.excursion (a : Checked) (o : Oct.Checked) (hL : Covers s N L) (hD : Shade s N D) :
    side ((run s N).pos.1-s.pos.1).toNat ≤
      (inner L s.pos.1 (run s N).pos.1).length+31*(right D s.pos.1).length := by
  by_cases he : (run s N).pos.1≤s.pos.1
  · simp [show ((run s N).pos.1-s.pos.1).toNat=0 by omega,Lace.side,work]
  let d := ((run s N).pos.1-s.pos.1).toNat-1
  let X := s.pos.1+1
  let Y := (run s N).pos.1
  have hd : X+(d:Int)=Y := by unfold d X Y;omega
  let f := bill L
  let g := fun (z : Int) (w : Nat) => bill (stamps D w) z
  have h₁ : work d≤Oct.cash (charged f g) X d := by
    have h : Oct.Offers s N X f g := fun c _ => hD.offer hL c
    exact a.settle o h (by unfold X;omega) (Int.le_of_eq hd)
  let B := fund (inner L s.pos.1 Y) (right D s.pos.1)
  have h₂ : Oct.cash (charged f g) X d=Oct.cash (bill B) X d := by
    apply Oct.shifted
    intro k hk
    have h0 : s.pos.1<X+k := by unfold X;omega
    have h1 : X+k<Y := by omega
    simp only [B,fund,bill_append,copies_bill,bill_inner _ h0 h1,
      stamps_right D _ h0,charged,f,g]
  rw [h₂,Oct.cash_value] at h₁
  rw [←fund_size]
  exact Nat.le_trans h₁ (money_le B _ _)

theorem Checked.eastern (a : Checked) (o : Oct.Checked) (hL : Covers s N L) (hD : Shade s N D) (hj : j≤N) :
    side ((run s j).pos.1-s.pos.1).toNat ≤
      (inner L s.pos.1 (run s j).pos.1).length+31*(right D s.pos.1).length :=
  a.excursion o (s:=s) (N:=j) (fun i hi => hL i (by omega)) (fun i hi => hD i (by omega))

theorem Checked.western (a : Checked) (o : Oct.Checked) (hL : Covers s N L) (hD : Shade s N D) (hi : i≤N) :
    side (s.pos.1-(run s i).pos.1).toNat ≤
      (inner L (run s i).pos.1 s.pos.1).length+31*(left D s.pos.1).length := by
  have hh := a.eastern o (turn_cover hL) (turn_drawn hD) hi
  rw [rotate_run] at hh
  simp only [rotateState,rotatePoint] at hh
  rw [show -(run s i).pos.1 - -s.pos.1=s.pos.1-(run s i).pos.1 by omega,
    turn_inner,turn_right] at hh
  exact hh

end LangtonsAnt.Basin.Lace
