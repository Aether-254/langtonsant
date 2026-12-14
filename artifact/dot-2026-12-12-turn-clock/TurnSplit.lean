import TurnWeights
import PoseLaw

/-!
# From a turn table to a pose toll

After subtracting the flip share, the alternating contrast of the
2×2 table is zero modulo m. Hence each price decomposes as an arrival
part plus a departure part. The latter is moved to the next pose,
with a telescoping correction at the two endpoints.
-/
namespace LangtonsAnt.ReadClock

def entrance (a : Int) (G : TurnToll) (W : Point → Int) (q : Point) (d : Direction) : Int :=
  if d=firstDir a q then G q (firstDir a q) false - W q
  else G q (secondDir a q) true + W q

def departure (a : Int) (G : TurnToll) (W : Point → Int) (q : Point) (d : Direction) : Int :=
  if d=turn true (firstDir a q) then
    G q (firstDir a q) true - G q (firstDir a q) false + 2*W q
  else 0

def retime (a : Int) (G : TurnToll) (W : Point → Int) (q : Point) (d : Direction) : Int :=
  departure a G W (previous q d) d

def reduceTurn (a : Int) (G : TurnToll) (W : Point → Int) (q : Point) (d : Direction) : Int :=
  entrance a G W q d + retime a G W q d

private theorem options {a : Int} {q : Point} {d : Direction} (h : Allowed a q d) :
    d = firstDir a q ∨ d = secondDir a q := by
  rcases axes a q with ⟨ht,hf,hs⟩|⟨ht,hf,hs⟩ <;> rw [hf,hs] <;> cases d <;>
    simp [Allowed,Direction.horizontal] at h ⊢ <;>
    unfold Across at ht <;> omega

private theorem separate {m a : Int} {G : TurnToll} {W : Point → Int}
    {q : Point} {d : Direction} (h : m ∣ contrast a G q - 4*W q)
    (hd : Allowed a q d) (b : Bool) :
    m ∣ G q d b - entrance a G W q d - departure a G W q (turn b d) -
      turnSign b * W q := by
  have he : (G q d b - entrance a G W q d - departure a G W q (turn b d) -
      turnSign b * W q = 0) ∨
      (G q d b - entrance a G W q d - departure a G W q (turn b d) -
      turnSign b * W q = contrast a G q - 4*W q) := by
    rcases options hd with rfl|rfl <;> cases b <;> unfold contrast entrance departure <;>
      rcases axes a q with ⟨_,hf,hs⟩|⟨_,hf,hs⟩ <;> rw [hf,hs] <;>
      simp [turnSign,turn,Direction.left,Direction.right] <;> omega
  rcases he with hx|hx
  · exact carry (Int.dvd_zero _) hx.symm
  · exact carry h hx.symm

theorem turn_split {m a : Int} {G : TurnToll} {W : Point → Int}
    (h : ∀ q, m ∣ contrast a G q - 4*W q) (q : Point) (d : Direction)
    (hd : Allowed a q d) (b : Bool) :
    m ∣ G q d b - reduceTurn a G W q d +
      -retime a G W (move q (turn b d)) (turn b d) - -retime a G W q d -
      turnSign b * W q := by
  apply carry (separate (h q) hd b)
  unfold reduceTurn retime
  rw [previous_move]
  omega

theorem down_to_pose {m a : Int} {G : TurnToll} {W V : Point → Int} {P : Toll}
    (h : ∀ q, m ∣ contrast a G q - 4*W q) (ht : TurnLaw m a G V P) :
    PoseLaw m a (reduceTurn a G W) (fun q => V q - W q)
      (fun q d => P q d - retime a G W q d) := by
  intro q d hd b
  apply carry (Int.dvd_sub (ht q d hd b) (turn_split h q d hd b))
  dsimp only
  rw [Int.mul_sub]
  omega

theorem up_to_turn {m a : Int} {G : TurnToll} {W V : Point → Int} {P : Toll}
    (h : ∀ q, m ∣ contrast a G q - 4*W q)
    (ht : PoseLaw m a (reduceTurn a G W) V P) :
    TurnLaw m a G (fun q => V q + W q)
      (fun q d => P q d + retime a G W q d) := by
  intro q d hd b
  apply carry (Int.dvd_add (ht q d hd b) (turn_split h q d hd b))
  dsimp only
  rw [Int.mul_add]
  omega

end LangtonsAnt.ReadClock
