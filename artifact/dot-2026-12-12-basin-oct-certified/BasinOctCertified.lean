import BasinOctReport
import BasinOctPieceTwo
import BasinOctPieceThree
import BasinOctPieceFour
import BasinOctPieceFive
import BasinOctPieceHole2
import BasinOctPieceHole5
import BasinOctPieceEmpty
import BasinOctGate60
import BasinOctGate61
import BasinOctGate70
import BasinOctGate71

/-! Eight-rate consequences with all launch tables discharged. -/
namespace LangtonsAnt.Basin.Oct
open Ripple.Fibre Oblique.Clock

theorem parts : Parts :=
  ⟨readyTwo,readyThree,readyFour,readyFive,readyHole2,readyHole5,readyEmpty⟩

theorem six_checked : Closed 6 := by
  intro a hl hu
  rcases show a=0 ∨ a=1 by omega with rfl|rfl
  · exact ⟨T60.index,T60.zero,T60.complete⟩
  · exact ⟨T61.index,T61.zero,T61.complete⟩

theorem seven_checked : Closed 7 := by
  intro a hl hu
  rcases show a=0 ∨ a=1 by omega with rfl|rfl
  · exact ⟨T70.index,T70.zero,T70.complete⟩
  · exact ⟨T71.index,T71.zero,T71.complete⟩

theorem checked : Checked := ⟨parts,six_checked,seven_checked⟩

variable {s : State} {P T N K C B : Nat} {v : Point} {X : Int} {L : List Point}

theorem local_block (hs : s.pos.1<X) (hc : Clear s X)
    (he : X+12≤(run s N).pos.1) (hL : Covers s N L) : Earns L X :=
  checked.local_block hs hc he hL

theorem fresh (hs : s.pos.1<X) (hc : Clear s X) (hL : Covers s N L) :
    work ((run s N).pos.1-X).toNat ≤ amount L X ((run s N).pos.1-X).toNat :=
  checked.fresh hs hc hL

theorem floor (hf : FiniteSupport s.board) (h : HighwayFrom s T P v) (hp : 0<P) :
    8*peak v≤(rankZeroReps P (readColor (run s T))).length :=
  checked.classes hf h hp

theorem rate (hf : FiniteSupport s.board) (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) : 8*peak v≤K :=
  checked.rate hf h hp hk

theorem pays (hf : FiniteSupport s.board) (h : HighwayFrom s T P v) (hp : 0<P) :
    ∃ k, 8*peak v≤k ∧ Grows (volume s) P k :=
  checked.pays hf h hp

theorem survey_rate (hf : FiniteSupport s.board) (hp : 0<P) (h : HighwayFrom s T P v)
    (hb : Growth.Base s T P B) (g : Growth.Gate v B K) :
    8*speed v≤Survey.gain s (T+P*K) P :=
  checked.survey_rate hf hp h hb g

theorem cost (s : State) (N : Nat) :
    total (Spray.travel s N)≤volume s N+37*Wing.projected s N 0 N :=
  checked.travel s N

theorem endpoint (s : State) (N : Nat) :
    8*Spray.travel s N≤volume s N+37*Wing.projected s N 0 N+38 :=
  checked.displacement s N

theorem any_window (s : State) (i n : Nat) :
    8*peak (subPoint (run s (i+n)).pos (run s i).pos)≤
      volume (run s i) n+37*Spray.initiallyBlack (run s i) n+38 :=
  checked.any_window s i n

theorem diameter (s : State) {i j : Nat} (hi : i≤N) (hj : j≤N) :
    8*Wing.apart s i j≤volume s N+37*Wing.projected s N i j+74 :=
  checked.diameter hi hj s

theorem limit (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) (hc : Grows (Spray.initiallyBlack s) P C) :
    8*peak v≤K+weight (peak v)*C :=
  checked.limit h hp hk hc

theorem exact_mask (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) :
    8*peak v≤K+price (peak v) (Screen.mask s T P v) :=
  checked.exact_cost h hp hk

theorem by_runs (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) :
    8*peak v≤K+6*Screen.q s T P v+31*Screen.f s T P v :=
  checked.layer h hp hk

end LangtonsAnt.Basin.Oct
