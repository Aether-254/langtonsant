import BasinBook0
import BasinBook1
import BasinWingPair
import BasinScreenPaired

/-! Seven-rate consequences with the Basin.Ribbon table pair discharged. -/
namespace LangtonsAnt.Basin.Ribbon
open Ripple.Fibre Oblique.Clock

theorem checked : Checked := by
  intro a hl hu
  rcases show a=0 ∨ a=1 by omega with rfl|rfl
  · exact ⟨book0,approved0⟩
  · exact ⟨book1,approved1⟩

variable {s : State} {P T N K C B : Nat} {v : Point} {X : Int}

theorem ladder (hs : s.pos.1<X) (hc : Clear s X) (he : X+9≤(run s N).pos.1) :
    Many s N X 7 ∨ Many s N (X+1) 8 :=
  checked.ladder hs hc he

theorem floor (hf : FiniteSupport s.board) (h : HighwayFrom s T P v) (hp : 0<P) :
    7*peak v≤(rankZeroReps P (readColor (run s T))).length :=
  checked.floor hf h hp

theorem rate (hf : FiniteSupport s.board) (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) : 7*peak v≤K :=
  checked.rate hf h hp hk

theorem pays (hf : FiniteSupport s.board) (h : HighwayFrom s T P v) (hp : 0<P) :
    ∃ k, 7*peak v≤k ∧ Grows (volume s) P k :=
  checked.pays hf h hp

theorem survey_rate (hf : FiniteSupport s.board) (hp : 0<P) (h : HighwayFrom s T P v)
    (hb : Growth.Base s T P B) (g : Growth.Gate v B K) :
    7*speed v≤Survey.gain s (T+P*K) P :=
  checked.survey_rate hf hp h hb g

theorem cost (s : State) (N : Nat) :
    Tier.total (Spray.travel s N) 2≤volume s N+25*Wing.projected s N 0 N :=
  Wing.Charge.travel (R:=2) (Wing.seven_charge checked) s N

theorem endpoint (s : State) (N : Nat) :
    7*Spray.travel s N≤volume s N+25*Wing.projected s N 0 N+26 :=
  Wing.seven_displacement checked s N

theorem any_window (s : State) (i n : Nat) :
    7*peak (subPoint (run s (i+n)).pos (run s i).pos)≤
      volume (run s i) n+25*Spray.initiallyBlack (run s i) n+26 :=
  checked.any_window s i n

theorem diameter (s : State) {i j : Nat} (hi : i≤N) (hj : j≤N) :
    7*Wing.apart s i j≤volume s N+25*Wing.projected s N i j+50 :=
  Wing.seven_diameter checked s hi hj

theorem limit (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) (hc : Grows (Spray.initiallyBlack s) P C) :
    7*peak v≤K+(min 1 (peak v)+2*min 3 (peak v)+2*min 9 (peak v))*C :=
  Tier.paired_limit checked h hp hk hc

theorem exact_mask (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) :
    7*peak v≤K+Screen.cost (peak v) (Screen.mask s T P v) 2 :=
  Screen.paired_exact checked h hp hk

theorem clustered (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) :
    7*peak v≤K+Screen.price (peak v) (Screen.q s T P v) (Screen.f s T P v) 2 :=
  Screen.paired_clustered checked h hp hk

theorem by_runs (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) :
    7*peak v≤K+5*Screen.q s T P v+20*Screen.f s T P v :=
  Screen.paired_layers checked h hp hk

end LangtonsAnt.Basin.Ribbon
