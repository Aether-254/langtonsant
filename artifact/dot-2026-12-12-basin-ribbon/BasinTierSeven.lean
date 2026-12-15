import BasinTierPaid
import BasinTierWindows
import BasinCycle

/-!
# Conditional seven-rate conclusions from the paired tables

The additional unit has the same nine-column horizon. A deficit
of one is passed forward and charged only to its unique successor.
-/
namespace LangtonsAnt.Basin.Tier
open Spray Ripple.Fibre

variable {s : State} {P T K C : Nat} {c : Int} {v : Point}

theorem paired_residue (tab : Ribbon.Checked) (h : HighwayFrom s 0 P v)
    (hp : 0<P) (hv : 0<v.1) (hc : 0≤c) (hc' : c<v.1) :
    6≤bill (assets s P v 2) c ∧
      (7≤bill (assets s P v 2) c ∨ 8≤bill (assets s P v 2) (if c+1=v.1 then 0 else c+1)) := by
  obtain ⟨X,N,hm,hs,he,hg⟩ := choose h hv hc hc'
  have ho := late_offer h hp hv hg N
  have hn := late_offer h hp hv (X:=X+1) (fun i hi => by have := hg i hi;omega) N
  have hh := Offer.seven tab ho hn hs he
  rw [step_mod hv hm,hm] at hh
  rw [assets_bill,assets_bill]
  omega

theorem paired_east (tab : Ribbon.Checked) (h : HighwayFrom s 0 P v)
    (hp : 0<P) (hv : 0<v.1) :
    7*v.1.natAbs≤(rankZeroReps P (readColor s)).length+
      weight v.1.natAbs 2*(dark P (readColor s)).length := by
  rw [←assets_length]
  apply circular
  intro c hc hc'
  rw [show (v.1.natAbs:Int)=v.1 by omega]
  exact paired_residue tab h hp hv hc (by omega)

theorem paired_quotient (tab : Ribbon.Checked) (h : HighwayFrom s T P v) (hp : 0<P) :
    7*peak v≤(rankZeroReps P (readColor (run s T))).length+
      weight (peak v) 2*(dark P (readColor (run s T))).length :=
  along h hp 2 (paired_east tab)

theorem paired_limit (tab : Ribbon.Checked) (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) (hc : Grows (initiallyBlack s) P C) :
    7*peak v≤K+(min 1 (peak v)+2*min 3 (peak v)+2*min 9 (peak v))*C := by
  have hh := paired_quotient tab h hp
  rw [(occupied h hp).mp hk,identify h hp hc,weight] at hh
  exact hh

theorem paired_cost (tab : Ribbon.Checked) (s : State) (n : Nat) :
    total (travel s n) 2≤volume s n+25*initiallyBlack s n := by
  apply orient_cost 2
  intro u
  rw [←reach_volume]
  exact paid_endpoints tab (all_points u n) (drawn u n)

theorem paired_window (tab : Ribbon.Checked) (s : State) (i n : Nat) :
    7*peak (subPoint (run s (i+n)).pos (run s i).pos)≤
      volume (run s i) n+25*initiallyBlack (run s i) n+26 := by
  rw [run_add]
  have hh := paired_cost tab (run s i) n
  unfold total travel at hh
  omega

end LangtonsAnt.Basin.Tier
