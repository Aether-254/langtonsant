import BasinTierEndpoint
import BasinSeven

/-!
# A second nine-column unit, with a real successor as collateral

If the deepest clean cut has no seventh height, its neighbour
already supplied eight distinct heights *in the same shortened
prefix*. Both sets of heights persist in the original window.
-/
namespace LangtonsAnt.Basin.Tier
open Spray

variable {s : State} {N : Nat} {X : Int} {L D : List Point}
  {b b' : Nat} {f f' : Nat → Nat}

theorem Pass.eight (tab : Ribbon.Checked) (h : Pass s N X 9) (hs : s.pos.1<X) :
    Group s N X 7 ∨ Group s N (X+1) 8 := by
  obtain ⟨r,hr,hh,hc⟩ := h
  have he : X+9≤(run (Spray.Erased s X) r).pos.1 := by
    rw [←local_replay hh hc _ (Nat.le_refl _),hh.1];omega
  rcases tab.ladder (s:=Spray.Erased s X) hs (clean s X) he with h₁|h₂
  · exact Or.inl (Group.recover h₁ hr hh hc)
  · exact Or.inr (Group.recover h₂ hr hh hc)

theorem Offer.seven (tab : Ribbon.Checked)
    (h : Offer s N X b f) (hn : Offer s N (X+1) b' f')
    (hs : s.pos.1<X) (he : X+9≤(run s N).pos.1) :
    6≤b+f 1+2*f 3+2*f 9 ∧ (7≤b+f 1+2*f 3+2*f 9 ∨ 8≤b') := by
  have := h.nine hs he
  rcases pass_or_spot (w:=9) hs (by omega : X+(9:Nat)≤(run s N).pos.1) with ha|ha
  · rcases ha.eight tab hs with hx|hx
    · have := h.heights hx
      omega
    · have := hn.heights hx
      omega
  · have := h.black _ ha
    have := h.three hs (by omega)
    omega

theorem at_depth (tab : Ribbon.Checked) (hL : Covers s N L) (hD : Drawn s N D)
    (hs : s.pos.1<X) (he : X+9≤(run s N).pos.1) :
    6≤bill (fund L D 2) X ∧ (7≤bill (fund L D 2) X ∨ 8≤bill (fund L D 2) (X+1)) := by
  have hh := Offer.seven tab (offer hL hD X) (offer hL hD (X+1)) hs he
  rw [fund_bill,fund_bill]
  omega

def carry (A : List Point) (X : Int) (d k : Nat) : Nat :=
  if 1<k ∧ k+8≤d ∧ bill A (X+k-1)=6 then 1 else 0

theorem step_paid (tab : Ribbon.Checked) (hL : Covers s N L) (hD : Drawn s N D)
    (d k : Nat) (hd : d=((run s N).pos.1-s.pos.1).toNat) (hk : k<d) :
    fee d 2 k+carry (fund L D 2) s.pos.1 d k≤
      bill (fund L D 2) (s.pos.1+k)+carry (fund L D 2) s.pos.1 d (k+1) := by
  have hq : fee d 2 k≤7 := by unfold fee;split <;> (try split) <;> (try split) <;> omega
  unfold carry
  split
  · rename_i hc
    have hh := at_depth tab hL hD (X:=s.pos.1+k-1) (by omega) (by omega)
    rw [Int.sub_add_cancel] at hh
    omega
  · rw [Int.natCast_succ,←Int.add_assoc,Int.add_sub_cancel]
    unfold fee
    split
    · rename_i hz
      have hm := base hL D 2 (by omega)
      rw [hz,Int.natCast_zero,Int.add_zero]
      omega
    split
    · have hh := at_depth tab hL hD (X:=s.pos.1+k) (by omega) (by omega)
      split <;> omega
    · have hh := pay hL hD 2 (X:=s.pos.1+k) (by omega)
      split <;> omega

theorem paid_endpoints (tab : Ribbon.Checked) (hL : Covers s N L) (hD : Drawn s N D) :
    total ((run s N).pos.1-s.pos.1).toNat 2≤L.length+25*D.length := by
  rw [←fund_size L D 2]
  let d := ((run s N).pos.1-s.pos.1).toNat
  apply tally _ s.pos.1 d 2 (carry (fund L D 2) s.pos.1 d)
  · unfold carry;split <;> omega
  · exact fun k hk => step_paid tab hL hD d k rfl hk

end LangtonsAnt.Basin.Tier
