import BasinOctPrice
import BasinOctWindow
import BasinOctPanel

/-!
# Summary consequences of a verified pair of block tables

The hypothesis `Checked` remains visible here. It consists of seven
small split plans and four rooted launch trees (two band lengths and
two entry parities for each). No hypothesis about eventual translation
is needed for the finite-window results.
-/
namespace LangtonsAnt.Basin.Oct
open Spray Screen Ripple.Fibre Oblique.Clock

def weight (m : Nat) := Tier.weight m 2+min 12 m

variable {s : State} {T P N K C B : Nat} {v : Point}
  {X : Int} {L : List Point}

theorem Checked.fresh (a : Checked) (hs : s.pos.1<X) (hc : Clear s X)
    (hL : Covers s N L) :
    work ((run s N).pos.1-X).toNat ≤ amount L X ((run s N).pos.1-X).toNat := by
  rw [←cash_value]
  let g := fun (_ : Int) (_ : Nat) => 0
  have he : booked (bill L) g=bill L := by
    funext z
    simp [booked,g]
  rw [←he]
  apply settle
  intro x n hx hxy hn
  have ho : Offers s N x (bill L) g := by
    intro z hz
    refine ⟨fun h => h.charge hL (Nat.le_refl _),?_⟩
    rintro w ⟨i,hi,hz,_,hb⟩
    rw [hc _ (by omega)] at hb
    contradiction
  exact ho.next a (by omega) (by omega) hn

theorem Checked.pays (a : Checked) (hf : FiniteSupport s.board)
    (h : HighwayFrom s T P v) (hp : 0<P) :
    ∃ k, 8*peak v≤k ∧ Grows (volume s) P k :=
  ⟨_,a.classes hf h hp,(occupied h hp).mpr rfl⟩

theorem Checked.survey_rate (a : Checked) (hf : FiniteSupport s.board)
    (hp : 0<P) (h : HighwayFrom s T P v) (hb : Growth.Base s T P B)
    (g : Growth.Gate v B K) :
    8*speed v≤Survey.gain s (T+P*K) P := by
  rw [survey_classes hp h hb g]
  exact a.classes hf h hp

theorem Checked.any_window (a : Checked) (s : State) (i n : Nat) :
    8*peak (subPoint (run s (i+n)).pos (run s i).pos)≤
      volume (run s i) n+37*initiallyBlack (run s i) n+38 := by
  rw [run_add]
  have hh := a.displacement (run s i) n
  have := Wing.projected_le (run s i) n 0 n
  unfold Spray.travel at hh
  omega

theorem weight_bound {m q f c : Nat} (hq : q≤m) (hf : f≤q) (hc : q≤c) :
    clustered m q f≤weight m*c := by
  rw [clustered,weight,Nat.add_mul]
  apply Nat.add_le_add (Screen.classes hq hf hc)
  by_cases ho : 12≤m
  · rw [Nat.min_eq_left ho]
    omega
  rw [Nat.min_eq_right (by omega : m≤12)]
  by_cases hz : c=0
  · rw [hz,Nat.mul_zero];omega
  exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_mul_of_pos_right m (by omega))

theorem Checked.limit (a : Checked) (h : HighwayFrom s T P v)
    (hp : 0<P) (hk : Grows (volume s) P K) (hc : Grows (initiallyBlack s) P C) :
    8*peak v≤K+weight (peak v)*C :=
  Nat.le_trans (a.clusters h hp hk) (Nat.add_le_add_left
    (weight_bound (q_le _ _ _ _) (f_le _ _ _ _) (q_gain h hp hc)) K)

end LangtonsAnt.Basin.Oct
