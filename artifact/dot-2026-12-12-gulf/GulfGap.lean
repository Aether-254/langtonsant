import CurrentPair

/-!
# Four ticks of stable-time separation at arbitrary diagonal winding

The phase clock is well defined modulo four on each translation
class, including when the horizontal displacement is odd. Therefore
two ordered phases cost at least four ticks. Equality forces the
opposite read color, since no third phase can lie strictly between.
-/
namespace LangtonsAnt.OddTransit.Gulf
open TwoCellDiagonal
open Light (score atRow same_lane_iff)
variable {P : Nat} {r : Nat → Bool} {i j : Nat}

theorem horizontal_clock (r : Nat → Bool) (i : Nat) :
    (2 * (wordPos r i).1 -
      (if (inDir r i).horizontal then (1 : Int) else 0) - (i : Int)) % 4 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (2 * (move (wordPos r i) (turn (r i) (inDir r i))).1 -
      (if (turn (r i) (inDir r i)).horizontal then (1 : Int) else 0) -
      ((i+1 : Nat) : Int)) % 4 = 0
    cases hd : inDir r i <;> cases hc : r i <;>
      simp only [hd, turn, Bool.false_eq_true, ↓reduceIte, Direction.horizontal,
        Direction.left, Direction.right, move] at ih ⊢ <;> omega


theorem time_gap (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hi : i < P) (hj : j < P)
    (hc : Drift.SameClass (wordDrift P r) (wordPos r i) (wordPos r j))
    (hr : Drift.stableRank P r i < Drift.stableRank P r j) :
    Drift.stableTime (wordDrift P r) P r i + 4 ≤ Drift.stableTime (wordDrift P r) P r j := by
  have hn := (Drift.stableRank_lt_iff_stableTime_lt rfl h.2.1 hi hj hc).mp hr
  have ht := (same_lane_iff hz).mp hc |>.1
  unfold atRow at ht
  have xi := horizontal_clock r i
  have xj := horizontal_clock r j
  rw [inDir_horizontal_eq,ht] at xi
  rw [inDir_horizontal_eq] at xj
  have hp : (2*(wordDrift P r).1-(P:Int))%4=0 := by
    have hP := horizontal_clock r P
    rw [show inDir r P = .north from h.1] at hP
    simpa [Direction.horizontal,wordDrift] using hP
  let a := Drift.lift (wordDrift P r) (wordPos r i)
  let b := Drift.lift (wordDrift P r) (wordPos r j)
  have hm : ((b-a)*(2*(wordDrift P r).1-(P:Int)))%4 = 0 := by
    rw [Int.mul_emod,hp,Int.mul_zero];rfl
  rw [Int.mul_sub,Int.mul_left_comm (b-a) 2,Int.mul_comm (b-a) (P:Int),Int.mul_sub] at hm
  have he : (wordPos r j).1 = (wordPos r i).1 + (b-a)*(wordDrift P r).1 :=
    congrArg Prod.fst (Drift.sameClass_eq_add_scale hc)
  unfold a b at hm he
  unfold Drift.stableTime at hn ⊢
  omega

theorem score_gap (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 0 < (wordDrift P r).1) (hi : i < P) (hj : j < P)
    (hc : Drift.SameClass (wordDrift P r) (wordPos r i) (wordPos r j))
    (hr : Drift.stableRank P r i < Drift.stableRank P r j) :
    score P r i + 4*(wordDrift P r).1 ≤ score P r j := by
  have hm := Int.mul_le_mul_of_nonneg_right (time_gap h hz hi hj hc hr) (Int.le_of_lt hk)
  unfold Drift.stableTime at hm
  rw [Int.add_mul,Int.sub_mul,Int.sub_mul,Int.mul_assoc (P:Int),Int.mul_assoc (P:Int)] at hm
  have he := congrArg Prod.fst (Drift.sameClass_eq_add_scale hc)
  simp only [addPoint,scalePoint,Int.sub_mul] at he
  have hs := congrArg (fun n => (P:Int)*n) he
  simp only [Int.mul_add,Int.mul_sub] at hs
  unfold score
  omega

end LangtonsAnt.OddTransit.Gulf
