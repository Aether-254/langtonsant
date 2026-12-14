import PoseLap
import TurnSplit

/-!
# Local classification for a turn-toll clock

Use the directed lap selected by the conserved axis. Take four
times the sum of actual tolls around it, then subtract the total
local contrast for a white lap or add it for a black lap. This
integer signature is independent of any choice of flip weights.
-/
namespace LangtonsAnt.ReadClock

def contrastSum (a : Int) (G : TurnToll) (x y : Int) : Int :=
  contrast a G (x,y) + contrast a G (x+1,y) + contrast a G (x,y+1) + contrast a G (x+1,y+1)

def signature (a : Int) (G : TurnToll) (x y : Int) : Int :=
  if Across a (x+1,y+1) then
    4*(G (x,y) .west false + G (x+1,y) .south false +
      G (x,y+1) .north false + G (x+1,y+1) .east false) - contrastSum a G x y
  else
    4*(G (x,y) .south true + G (x+1,y) .east true +
      G (x,y+1) .west true + G (x+1,y+1) .north true) + contrastSum a G x y

def SpinRule (m a : Int) (G : TurnToll) : Prop := ∀ x y, m ∣ signature a G x y

set_option maxHeartbeats 1300000 in
theorem signature_diff {m a : Int} {G : TurnToll} {W : Point → Int}
    (h : ∀ p, m ∣ contrast a G p - 4*W p) (x y : Int) :
    m ∣ signature a G x y - 4*lap a (reduceTurn a G W) x y := by
  have hh := Int.dvd_add
    (Int.dvd_add (h (x,y)) (h (x+1,y)))
    (Int.dvd_add (h (x,y+1)) (h (x+1,y+1)))
  unfold signature lap contrastSum
  split
  · rename_i ht
    obtain ⟨hu,hv,hw,hz⟩ := white_lap ht
    have hs := Int.dvd_add
      (Int.dvd_add (turn_split h _ _ hu false) (turn_split h _ _ hv false))
      (Int.dvd_add (turn_split h _ _ hw false) (turn_split h _ _ hz false))
    simp [move,turn,Direction.right,turnSign] at hs
    have hd := Int.dvd_add hs hs
    apply carry (Int.dvd_sub (Int.dvd_add hd hd) hh)
    omega
  · rename_i ht
    obtain ⟨hu,hv,hw,hz⟩ := black_lap ht
    have hs := Int.dvd_add
      (Int.dvd_add (turn_split h _ _ hu true) (turn_split h _ _ hv true))
      (Int.dvd_add (turn_split h _ _ hw true) (turn_split h _ _ hz true))
    simp [move,turn,Direction.left,turnSign] at hs
    have hd := Int.dvd_add hs hs
    apply carry (Int.dvd_add (Int.dvd_add hd hd) hh)
    omega

theorem spin_test {m a : Int} {G : TurnToll} {W : Point → Int}
    (h : ∀ p, m ∣ contrast a G p - 4*W p) :
    SpinRule m a G ↔ LapRule m a (reduceTurn a G W) := by
  constructor
  · intro hv x y
    exact carry (Int.dvd_sub (hv x y) (signature_diff h x y)) (by omega)
  · intro hv x y
    exact carry (Int.dvd_add (hv x y) (signature_diff h x y)) (by omega)

theorem turn_necessary {m a : Int} {G : TurnToll} {V : Point → Int} {P : Toll}
    (h : TurnLaw m a G V P) : Solvable m a G ∧ SpinRule m a G := by
  have hx := contrast_order h
  refine ⟨local_solvable h,(spin_test hx).mpr ?_⟩
  exact (pose_iff _ _ _).mp ⟨_,_,down_to_pose hx h⟩

def reduced (m a : Int) (G : TurnToll) : Toll := reduceTurn a G (share m a G)

def turnWeights (m a : Int) (G : TurnToll) (p : Point) : Int :=
  poseWeights a (reduced m a G) p + share m a G p

def turnPotential (m a : Int) (G : TurnToll) (p : Point) (d : Direction) : Int :=
  posePotential a (reduced m a G) p d + retime a G (share m a G) p d

theorem turn_sufficient {m a : Int} {G : TurnToll}
    (hc : Solvable m a G) (hs : SpinRule m a G) :
    TurnLaw m a G (turnWeights m a G) (turnPotential m a G) := by
  have hh := share_order hc
  have hu := (lap_test _ _ _).mp ((spin_test hh).mp hs)
  exact up_to_turn hh (pose_sufficient hu)

theorem turn_classification (m a : Int) (G : TurnToll) :
    (∃ W P, TurnLaw m a G W P) ↔ Solvable m a G ∧ SpinRule m a G := by
  constructor
  · rintro ⟨_,_,h⟩
    exact turn_necessary h
  · rintro ⟨hc,hs⟩
    exact ⟨_,_,turn_sufficient hc hs⟩

end LangtonsAnt.ReadClock
