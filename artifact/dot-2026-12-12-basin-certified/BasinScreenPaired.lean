import BasinScreenReport
import BasinRibbonBridge

/-! Conditional cyclic screen with the paired-height allowance. -/
namespace LangtonsAnt.Basin.Screen
open Tier Spray Ripple.Fibre

variable {s : State} {P T K C : Nat} {c : Int} {v : Point}

theorem paired_residue (tab : Ribbon.Checked) (h : HighwayFrom s 0 P v)
    (hp : 0<P) (hv : 0<v.1) (hc : 0≤c) (hc' : c<v.1) :
    6≤bill (bank s P v 2) c ∧
      (7≤bill (bank s P v 2) c ∨ 8≤bill (bank s P v 2) (if c+1=v.1 then 0 else c+1)) := by
  obtain ⟨X,N,hm,hs,he,hg⟩ := choose h hv hc hc'
  have ho := Screen.offer h hp hv hg N
  have hn := Screen.offer h hp hv (X:=X+1) (fun i hi => by have := hg i hi;omega) N
  have hh := Offer.seven tab ho hn hs he
  rw [step_mod hv hm,hm] at hh
  rw [bank_bill,bank_bill]
  omega

theorem paired_east (tab : Ribbon.Checked) (h : HighwayFrom s 0 P v)
    (hp : 0<P) (hv : 0<v.1) :
    7*v.1.natAbs≤(rankZeroReps P (readColor s)).length+
      cost v.1 (residues s P v) 2 := by
  rw [←bank_size]
  apply circular
  intro c hc hc'
  rw [show (v.1.natAbs:Int)=v.1 by omega]
  exact paired_residue tab h hp hv hc (by omega)


theorem paired_exact (tab : Ribbon.Checked) (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) :
    7*peak v≤K+cost (peak v) (mask s T P v) 2 :=
  East.exact_cost (R:=2) (paired_east tab) h hp hk

theorem paired_clustered (tab : Ribbon.Checked) (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) :
    7*peak v≤K+price (peak v) (q s T P v) (f s T P v) 2 :=
  East.clustered (R:=2) (paired_east tab) h hp hk

theorem paired_layers (tab : Ribbon.Checked) (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) :
    7*peak v≤K+5*q s T P v+20*f s T P v := by
  have hh := paired_clustered tab h hp hk
  unfold price at hh
  omega

end LangtonsAnt.Basin.Screen
