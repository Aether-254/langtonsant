import LightOrder
import LightMeter

/-!
# Projecting the Langton trajectory to the linear checker

The potential k·i − P·x_i absorbs the period seam. On a common
translation class its difference is k times the stable-time
difference. Vertical departures change the potential by k regardless
of their direction. Thus a white predecessor *in the even row*
induces the same comparison between the departure labels.
-/
namespace LangtonsAnt.OddTransit.Light
open TwoCellDiagonal
variable {P : Nat} {r : Nat → Bool} {t : Int} {i j : Nat}

def score (P : Nat) (r : Nat → Bool) (i : Nat) : Int :=
  (i : Int)*(wordDrift P r).1 - (P : Int)*(wordPos r i).1

def stepX : Direction → Int
  | .east => 1 | .west => -1 | _ => 0

private theorem moveX (p : Point) (d : Direction) : (move p d).1 = p.1 + stepX d := by
  cases d <;> simp [move,stepX] <;> omega

theorem score_step (hi : i < P) (r : Nat → Bool) :
    score P r (nextPhase P i) =
      score P r i + (wordDrift P r).1 - stepX (outDir r i) * (P : Int) := by
  have he : score P r (nextPhase P i) = score P r (i+1) := by
    rw [nextPhase_eq_ite hi]
    split
    · rfl
    · have e : i+1 = P := by omega
      rw [e]
      unfold score wordDrift
      have h₀ : (wordPos r 0).1 = 0 := rfl
      simp [h₀]
  have hx : (wordPos r (i+1)).1 = (wordPos r i).1 + stepX (outDir r i) :=
    moveX (wordPos r i) (outDir r i)
  rw [he]
  unfold score
  rw [hx,Int.mul_add,Int.mul_comm (P:Int) (stepX _),Int.natCast_add,Int.add_mul]
  simp only [Int.natCast_one,Int.one_mul]
  omega

theorem lane_step (hi : i < P) (r : Nat → Bool) :
    (wordDrift P r).1 ∣ (wordPos r (nextPhase P i)).1 - (wordPos r i).1 - stepX (outDir r i) := by
  obtain ⟨z,hz⟩ := (Drift.successor_class (w:=r) rfl hi).symm
  have he := congrArg Prod.fst hz
  change (wordPos r (nextPhase P i)).1 =
    (move (wordPos r i) (outDir r i)).1 + z * (wordDrift P r).1 at he
  rw [moveX] at he
  exact ⟨z,by rw [Int.mul_comm];omega⟩

theorem lane_prior (h : predecessor P r i j) :
    (wordDrift P r).1 ∣ (wordPos r i).1 - (wordPos r j).1 := by
  obtain ⟨z,hz⟩ := h.1
  have he := congrArg Prod.fst hz
  simp only [addPoint,scalePoint] at he
  exact ⟨z,by rw [Int.mul_comm];omega⟩

theorem score_prior (h : ConsistentWord P r) (hk : 2 ≤ (wordDrift P r).1)
    (hi : i < P) (hj : j < P) (hp : predecessor P r i j) :
    score P r j < score P r i := by
  have hr := (Drift.stableRank_lt_iff_stableTime_lt rfl h.2.1 hj hi hp.1).mp
    (Nat.lt_of_succ_le (Nat.le_of_eq hp.2))
  have hm := Int.mul_lt_mul_of_pos_right hr (show 0 < (wordDrift P r).1 by omega)
  unfold Drift.stableTime at hm
  rw [Int.sub_mul,Int.sub_mul,Int.mul_assoc (P:Int),Int.mul_assoc (P:Int)] at hm
  have he := congrArg Prod.fst (Drift.sameClass_eq_add_scale hp.1)
  simp only [addPoint,scalePoint,Int.sub_mul] at he
  have hs := congrArg (fun n => (P:Int)*n) he
  simp only [Int.mul_add,Int.mul_sub] at hs
  unfold score
  omega

namespace Band
open Node
variable (A : Band P r t) {x y : Node}

def meter (hk : 2 ≤ (wordDrift P r).1) : Meter where
  k := (wordDrift P r).1
  P := P
  lanes := hk
  pos := by have := A.word.period_pos;omega
  x n := (wordPos r (A.phase n)).1
  score n := score P r (A.phase n)

theorem from_white (hk : 2 ≤ (wordDrift P r).1) (hx : x ∈ whites) :
    (A.meter hk).before x (mate x) :=
  ⟨lane_prior (A.white_pre hx),score_prior A.word hk (A.lt _) (A.lt _) (A.white_pre hx)⟩

theorem gap_score (x : Node) :
    score P r (A.middle x) = score P r (A.phase x) + (wordDrift P r).1 := by
  unfold middle
  rw [score_step (A.lt x)]
  rcases A.out_axis x with h|h <;> simp [h,stepX]

theorem gap_lane (x : Node) :
    (wordDrift P r).1 ∣ (wordPos r (A.middle x)).1 - (wordPos r (A.phase x)).1 := by
  have he := lane_step (A.lt x) r
  rcases A.out_axis x with h|h <;> simpa [h,stepX,middle] using he

theorem gap_in (h : A.link x y) :
    inDir r (A.middle x) = if high x then .south else .north :=
  (inDir_nextPhase A.word.1 (A.lt x)).trans (A.source_dir h.1)

theorem gap_out (h : A.link x y) :
    outDir r (A.middle x) = if high y then .east else .west := by
  rw [← inDir_nextPhase A.word.1 (A.middle_lt x), h.2,A.target_dir (A.reaches h)]

theorem color (h : A.link x y) : lit (x,y) = !(r (A.middle x)) := by
  have he := A.gap_out h
  unfold outDir at he
  rw [A.gap_in h] at he
  cases h₁ : high x <;> cases h₂ : high y <;> cases h₃ : r (A.middle x) <;>
    simp [lit,h₁,h₂,h₃,turn,Direction.right,Direction.left] at he ⊢

theorem projection (hk : 2 ≤ (wordDrift P r).1) (h : A.link x y) :
    (A.meter hk).step x y := by
  have hx : stepX (outDir r (A.middle x)) = dx y := by
    rw [A.gap_out h]
    cases hh : high y <;> simp [dx,hh,stepX]
  have h₁ := score_step (A.middle_lt x) r
  have h₂ := lane_step (A.middle_lt x) r
  rw [h.2,hx,A.gap_score] at h₁
  rw [h.2,hx] at h₂
  simp only [Meter.step,meter]
  constructor
  · have hd := Int.dvd_add h₂ (A.gap_lane x)
    rw [show (wordPos r (A.phase y)).1 - (wordPos r (A.phase x)).1 - dx y =
      (wordPos r (A.phase y)).1 - (wordPos r (A.middle x)).1 - dx y +
        ((wordPos r (A.middle x)).1 - (wordPos r (A.phase x)).1) by omega]
    exact hd
  · omega

theorem echo (hk : 2 ≤ (wordDrift P r).1) (h : A.link x y) (hc : lit (x,y) = false) :
    ∃ z w, A.link z w ∧ lit (z,w) = true ∧ (A.meter hk).before z x := by
  have hr : r (A.middle x) = true := by rw [A.color h] at hc;simpa using hc
  have hm : A.middle x ∈ layerPhases P r (t+1) :=
    mem_layerPhases.mpr ⟨A.middle_lt x,(A.into x).mp h.1⟩
  obtain ⟨u,hu,cu,pu⟩ := white_predecessor A.word A.zero hm hr
  obtain ⟨ hup,hue⟩ := mem_layerPhases.mp hu
  obtain ⟨z,w,hl,hz⟩ := A.central hup hue
  subst u
  refine ⟨z,w,hl,by rw [A.color hl,cu];rfl,?_⟩
  have ht := score_prior A.word hk (A.middle_lt x) (A.middle_lt z) pu
  rw [A.gap_score,A.gap_score] at ht
  simp only [Meter.before,meter]
  constructor
  · have hd := Int.dvd_sub (Int.dvd_add (lane_prior pu) (A.gap_lane z)) (A.gap_lane x)
    rw [show (wordPos r (A.phase x)).1 - (wordPos r (A.phase z)).1 =
      (wordPos r (A.middle x)).1 - (wordPos r (A.middle z)).1 +
        ((wordPos r (A.middle z)).1 - (wordPos r (A.phase z)).1) -
        ((wordPos r (A.middle x)).1 - (wordPos r (A.phase x)).1) by omega]
    exact hd
  · omega

end Band
end LangtonsAnt.OddTransit.Light
