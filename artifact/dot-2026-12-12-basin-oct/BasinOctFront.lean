import BasinOctCycle
import BasinWingReport

/-!
# Finite excursions and their exact boundary profile

A positive excursion of length d uses only the d−1 columns strictly
between the origin and the endpoint. The last two get three each;
the six before that get five, the three before that seven, and all
earlier columns eight on average. A whole block can replace these
charges and never shortchanges its share of the profile.
-/
namespace LangtonsAnt.Basin.Oct
open Tier Wing Spray

def side (d : Nat) := work (d-1)
def total (d : Nat) := min 1 d + side d
def fund (L D : List Point) := Tier.fund L D 2 ++ stamps D 12

variable {s : State} {N i j : Nat} {L D : List Point}

theorem side_price (d : Nat) : 8*d≤side d+39 := by
  unfold side work
  omega

theorem total_price (d : Nat) : 8*d≤total d+38 := by
  unfold total side work
  omega

theorem fund_size (L D : List Point) :
    (fund L D).length=L.length+37*D.length := by
  rw [fund,List.length_append,Tier.fund_size,stamp_size]
  omega

theorem Checked.excursion (a : Checked) (hL : Covers s N L) (hD : Shade s N D) :
    side ((run s N).pos.1-s.pos.1).toNat ≤
      (inner L s.pos.1 (run s N).pos.1).length+37*(right D s.pos.1).length := by
  by_cases he : (run s N).pos.1≤s.pos.1
  · simp [show ((run s N).pos.1-s.pos.1).toNat=0 by omega,Oct.side,work]
  let d := ((run s N).pos.1-s.pos.1).toNat-1
  let X := s.pos.1+1
  let Y := (run s N).pos.1
  have hd : X+(d:Int)=Y := by unfold d X Y;omega
  let f := bill L
  let g := fun (z : Int) (w : Nat) => bill (stamps D w) z
  have h₁ : work d≤Oct.cash (booked f g) X d := by
    apply settle
    intro x n hx hxy hn
    have ho : Offers s N x f g := fun c _ => hD.offer hL c
    exact ho.next a (by unfold X at hx;omega) (hxy.trans hd) hn
  let B := fund (inner L s.pos.1 Y) (right D s.pos.1)
  have h₂ : Oct.cash (booked f g) X d=Oct.cash (bill B) X d := by
    apply shifted
    intro k hk
    have h0 : s.pos.1<X+k := by unfold X;omega
    have h1 : X+k<Y := by omega
    unfold B fund
    rw [bill_append,Wing.cash _ _ 2 h0 h1,stamps_right _ 12 h0,Tier.fund_bill]
    rfl
  rw [h₂,cash_value] at h₁
  rw [←fund_size]
  exact Nat.le_trans h₁ (money_le B _ _)

theorem Checked.eastern (a : Checked) (hL : Covers s N L) (hD : Shade s N D) (hj : j≤N) :
    side ((run s j).pos.1-s.pos.1).toNat ≤
      (inner L s.pos.1 (run s j).pos.1).length+37*(right D s.pos.1).length :=
  a.excursion (s:=s) (N:=j) (fun i hi => hL i (by omega)) (fun i hi => hD i (by omega))

theorem Checked.western (a : Checked) (hL : Covers s N L) (hD : Shade s N D) (hi : i≤N) :
    side (s.pos.1-(run s i).pos.1).toNat ≤
      (inner L (run s i).pos.1 s.pos.1).length+37*(left D s.pos.1).length := by
  have hh := a.eastern (turn_cover hL) (turn_drawn hD) hi
  rw [rotate_run] at hh
  simp only [rotateState,rotatePoint] at hh
  rw [show -(run s i).pos.1 - -s.pos.1=s.pos.1-(run s i).pos.1 by omega,
    turn_inner,turn_right] at hh
  exact hh

end LangtonsAnt.Basin.Oct
