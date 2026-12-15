import BasinGrowth
import FreshVolume

/-!
# The gated clock and the rank-zero clock count the same sites

This bridge identifies the two independent representations of
first visits at every prefix length and shows exactly which
integer the explicit gate recovers.
-/
namespace LangtonsAnt.Basin
open Ripple.Fibre Oblique.Clock

variable {s : State} {P T B K N : Nat} {v : Point} {X : Int}

theorem reach_volume (s : State) (n : Nat) : Survey.reach s n=volume s n := by
  have hm := volume_filter (a:=s) 0 n (Survey.fresh s) (fun j _ => by
    rw [Nat.zero_add,Survey.fresh_iff];rfl)
  rw [Nat.zero_add,show volume s 0=0 by rfl,Nat.zero_add] at hm
  simp only [Survey.reach,Survey.arrivals,Bool.and_true,List.length_map,hm]

theorem survey_column (hs : s.pos.1<X) (hc : Clear s X) (he : X+9≤(run s N).pos.1) :
    6≤bill (Survey.arrivals s (fun _ => true) N) X :=
  column hs hc he (fun i hi => Survey.arrivals_iff.mpr ⟨⟨i,hi,rfl⟩,rfl⟩)

theorem survey_reach (hs : s.pos.1<X) (hc : Clear s X) (N : Nat) :
    6*((run s N).pos.1-X-8).toNat≤Survey.reach s N :=
  footprint hs hc (fun i hi => Survey.arrivals_iff.mpr ⟨⟨i,hi,rfl⟩,rfl⟩)

theorem survey_classes (hp : 0<P) (h : HighwayFrom s T P v) (hb : Growth.Base s T P B)
    (g : Growth.Gate v B K) :
    Survey.gain s (T+P*K) P=(rankZeroReps P (readColor (run s T))).length := by
  symm
  apply (occupied h hp).mp
  refine ⟨T+P*K,?_⟩
  intro n hn
  rw [←reach_volume,←reach_volume,Survey.temporal hp h hb g hn]

theorem survey_rate (hf : FiniteSupport s.board) (hp : 0<P) (h : HighwayFrom s T P v)
    (hb : Growth.Base s T P B) (g : Growth.Gate v B K) :
    6*speed v≤Survey.gain s (T+P*K) P := by
  rw [survey_classes hp h hb g]
  exact occupied_floor hf h hp

end LangtonsAnt.Basin
