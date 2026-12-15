import BasinSprayCycle
import BasinTierSeven

/-!
# Public symbolic interface for the paired-column certificate

The table premise lives in LangtonsAnt.Basin.Ribbon. This module
neither supplies that premise nor uses unrelated ribbon plans.
-/
namespace LangtonsAnt.Basin.Ribbon
open Ripple.Fibre Oblique.Clock

variable {s : State} {P T B K : Nat} {v : Point}

theorem Checked.survey_rate (tab : Checked) (hf : FiniteSupport s.board)
    (hp : 0<P) (h : HighwayFrom s T P v)
    (hb : Growth.Base s T P B) (g : Growth.Gate v B K) :
    7*speed v≤Survey.gain s (T+P*K) P := by
  rw [survey_classes hp h hb g]
  exact tab.floor hf h hp

theorem Checked.pays (tab : Checked) (hf : FiniteSupport s.board)
    (h : HighwayFrom s T P v) (hp : 0<P) :
    ∃ k, 7*peak v≤k ∧ Grows (volume s) P k := by
  obtain ⟨k,hg⟩ := translated (a:=s) (P:=P) (U:=T) (fun _ hn => h.reads_periodic hn)
  exact ⟨k,tab.rate hf h hp hg,hg⟩

theorem Checked.any_window (tab : Checked) (s : State) (i n : Nat) :
    7*peak (subPoint (run s (i+n)).pos (run s i).pos)≤
      volume (run s i) n+25*Spray.initiallyBlack (run s i) n+26 :=
  Tier.paired_window tab s i n

theorem Checked.limit_uniform (tab : Checked) {C : Nat}
    (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) (hc : Grows (Spray.initiallyBlack s) P C) :
    7*peak v≤K+25*C := by
  apply Nat.le_trans (Tier.paired_limit tab h hp hk hc)
  exact Nat.add_le_add_left (Nat.mul_le_mul_right C (by omega)) _

end LangtonsAnt.Basin.Ribbon
