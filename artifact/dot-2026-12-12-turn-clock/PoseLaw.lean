import PoseGauge
import ClockCriterion
import ReadTimes

/-!
# Endpoint laws for arbitrary costs on poses

On either invariant axis class, the stride-two correction reduces
a cost that may see both position and direction to a site cost. The
explicit endpoint reading uses only the initial state, final board
and a list covering its changes.
-/
namespace LangtonsAnt.ReadClock
open BoardTrace

def PoseLaw (m a : Int) (J : Toll) (W : Point → Int) (P : Toll) : Prop :=
  ∀ q d, Allowed a q d → ∀ b,
    m ∣ J q d + -P (move q (turn b d)) (turn b d) - -P q d - turnSign b * W q

def poseWeights (a : Int) (J : Toll) : Point → Int := weights a (flat a J)

def posePotential (a : Int) (J : Toll) (q : Point) (d : Direction) : Int :=
  correction a J q d + potential (flat a J) q d

theorem pose_necessary {m a : Int} {J : Toll} {W : Point → Int} {P : Toll}
    (h : PoseLaw m a J W P) : SquareRule m (flat a J) := by
  apply necessary (a := a) (W := W) (P := fun q d => P q d - correction a J q d)
  intro q d hd b
  apply Int.emod_eq_zero_of_dvd
  apply carry (h q d hd b)
  have := flatten J q d hd (turn b d)
  dsimp only
  omega

theorem pose_sufficient {m a : Int} {J : Toll} (h : SquareRule m (flat a J)) :
    PoseLaw m a J (poseWeights a J) (posePotential a J) := by
  intro q d hd b
  apply carry (Int.dvd_of_emod_eq_zero (sufficient a h q d hd b))
  have := flatten J q d hd (turn b d)
  unfold poseWeights posePotential
  omega

theorem pose_classification (m a : Int) (J : Toll) :
    (∃ W P, PoseLaw m a J W P) ↔ SquareRule m (flat a J) := by
  constructor
  · rintro ⟨W,P,h⟩
    exact pose_necessary h
  · exact fun h => ⟨_,_,pose_sufficient h⟩

def poseTotal (J : Toll) (s : State) : Nat → Int
  | 0 => 0
  | n+1 => poseTotal J s n + J (run s n).pos (run s n).dir

def via (m : Int) (W : Point → Int) (P : Toll) (s : State) (c : Board)
    (xs : List Point) : Int :=
  let t := frame s c xs
  (P t.pos t.dir - P s.pos s.dir + bill W s.board c xs) % m

theorem pose_run {m : Int} (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs)
    {J : Toll} {W : Point → Int} {P : Toll} (h : PoseLaw m (axisParity s) J W P) :
    via m W P s (run s n).board xs = poseTotal J s n % m := by
  let H := fun r : State => -P r.pos r.dir
  have ht : (poseTotal J s n + H (run s n) - H s -
      bill W s.board (run s n).board xs) % m = 0 := by
    apply ledger s m W H (poseTotal J s) (by rfl) _ n hd (records_of_covers hc)
    intro k
    rw [poseTotal,show ∀ a b : Int, a+b-a=b by intros;omega,run_succ]
    have he : axisParity (run s k) = axisParity s % 2 := by
      rw [axisParity_run]
      simp [axisParity]
    exact Int.emod_eq_zero_of_dvd (h _ (run s k).dir he ((run s k).board (run s k).pos))
  unfold via
  rw [frame_run s n hd hc]
  dsimp only
  symm
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  apply carry (Int.dvd_of_emod_eq_zero ht)
  unfold H
  omega

def readPoseCost (m : Int) (J : Toll) (s : State) (c : Board) (xs : List Point) : Int :=
  via m (poseWeights (axisParity s) J) (posePotential (axisParity s) J) s c xs

theorem readPoseCost_run {m : Int} {J : Toll}
    (s : State) (n : Nat) {xs : List Point} (hd : xs.Nodup)
    (hc : Covers s.board (run s n).board xs) (h : SquareRule m (flat (axisParity s) J)) :
    readPoseCost m J s (run s n).board xs = poseTotal J s n % m :=
  pose_run s n hd hc (pose_sufficient h)

end LangtonsAnt.ReadClock
