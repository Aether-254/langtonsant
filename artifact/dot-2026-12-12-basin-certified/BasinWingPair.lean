import BasinWingReport
import BasinTierPaid

/-!
# Paired-height diameter adapter

The only additional premise is the explicit Basin.Ribbon bank
hypothesis. In particular no unverified table is asserted here.
-/
namespace LangtonsAnt.Basin.Wing
open Tier Spray

variable {s : State} {N i j : Nat} {X : Int} {L D : List Point}

theorem Shade.depth (tab : Ribbon.Checked) (hL : Covers s N L) (hD : Shade s N D)
    (hs : s.pos.1<X) (he : X+9≤(run s N).pos.1) :
    6≤bill (fund L D 2) X ∧ (7≤bill (fund L D 2) X ∨ 8≤bill (fund L D 2) (X+1)) := by
  have hh := Offer.seven tab (hD.offer hL X) (hD.offer hL (X+1)) hs he
  rw [fund_bill,fund_bill]
  omega

theorem projected_step (tab : Ribbon.Checked) (hL : Covers s N L) (hD : Shade s N D)
    (d k : Nat) (hd : d=((run s N).pos.1-s.pos.1).toNat) (hk0 : 0<k) (hk : k<d) :
    fee d 2 k+carry (fund L D 2) s.pos.1 d k≤
      bill (fund L D 2) (s.pos.1+k)+carry (fund L D 2) s.pos.1 d (k+1) := by
  have hq : fee d 2 k≤7 := by unfold fee;split <;> (try split) <;> (try split) <;> omega
  unfold carry
  split
  · rename_i hc
    have hh := Shade.depth tab hL hD (X:=s.pos.1+k-1) (by omega) (by omega)
    rw [Int.sub_add_cancel] at hh
    omega
  · rw [Int.natCast_succ,←Int.add_assoc,Int.add_sub_cancel]
    unfold fee
    rw [ite_eq_right (by omega : k≠0)]
    split
    · have hh := Shade.depth tab hL hD (X:=s.pos.1+k) (by omega) (by omega)
      split <;> omega
    · have hh := hD.pay hL 2 (X:=s.pos.1+k) (by omega)
      split <;> omega

theorem seven_charge (tab : Ribbon.Checked) : Charge 2 := by
  intro s N L D hL hD
  let d := ((run s N).pos.1-s.pos.1).toNat
  by_cases h : (run s N).pos.1≤s.pos.1
  · simp [show ((run s N).pos.1-s.pos.1).toNat=0 by omega,wing]
  suffices wing d 2≤(inner L s.pos.1 (s.pos.1+d)).length+25*(right D s.pos.1).length by
    rw [show s.pos.1+(d:Int)=(run s N).pos.1 by unfold d;omega] at this
    exact this
  apply pay_inner _ _ _ _ _ (carry (fund L D 2) s.pos.1 d)
  · unfold carry;split <;> omega
  · unfold carry;split <;> omega
  · exact fun k hk0 hk => projected_step tab hL hD d k rfl hk0 hk

theorem seven_diameter (tab : Ribbon.Checked) (s : State) (hi : i≤N) (hj : j≤N) :
    7*apart s i j≤Ripple.Fibre.volume s N+25*projected s N i j+50 :=
  Charge.diameter (R:=2) (seven_charge tab) (a:=7) (b:=27) (by decide) (fun d => by unfold wing;omega) hi hj s

theorem seven_displacement (tab : Ribbon.Checked) (s : State) (N : Nat) :
    7*Spray.travel s N≤Ripple.Fibre.volume s N+25*projected s N 0 N+26 := by
  have hh := Charge.travel (R:=2) (seven_charge tab) s N
  unfold total at hh
  omega

end LangtonsAnt.Basin.Wing
