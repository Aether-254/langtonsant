import SparkOrder
import SparkAccept

/-!
# The score between two white reads

At fixed translating class, the actual phase score orders the stable
ranks. Between any two different white reads of that class there is
an opposing black read. The two moves into the even row have identical
score increments, so this comparison is available on the source labels.
-/
namespace LangtonsAnt.OddTransit.Spark
open TwoCellDiagonal
open Light (atRow score lane stepX score_step lane_step lane_prior score_prior
  same_lane_iff lane_vertical)
variable {P : Nat} {r : Nat → Bool} {t : Int} {i j : Nat}

theorem score_lt (h : ConsistentWord P r) (hk : 2 ≤ (wordDrift P r).1)
    (hi : i < P) (hj : j < P) (hp : Drift.SameClass (wordDrift P r) (wordPos r j) (wordPos r i))
    (ho : Drift.stableRank P r j < Drift.stableRank P r i) :
    score P r j < score P r i := by
  have hr := (Drift.stableRank_lt_iff_stableTime_lt rfl h.2.1 hj hi hp).mp ho
  have hm := Int.mul_lt_mul_of_pos_right hr (show 0 < (wordDrift P r).1 by omega)
  unfold Drift.stableTime at hm
  rw [Int.sub_mul,Int.sub_mul,Int.mul_assoc (P:Int),Int.mul_assoc (P:Int)] at hm
  have he := congrArg Prod.fst (Drift.sameClass_eq_add_scale hp)
  simp only [addPoint,scalePoint,Int.sub_mul] at he
  have hs := congrArg (fun n => (P:Int)*n) he
  simp only [Int.mul_add,Int.mul_sub] at hs
  unfold score
  omega

theorem black_between (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1) (hi : i < P) (hj : j < P)
    (ci : r i = false) (cj : r j = false)
    (he : atRow r i=atRow r j) (hl : lane P r i=lane P r j)
    (ho : Drift.stableRank P r i < Drift.stableRank P r j) :
    ∃ u, u<P ∧ atRow r u=atRow r i ∧ lane P r u=lane P r i ∧
      r u=true ∧ score P r i < score P r u ∧ score P r u < score P r j := by
  have cc := (same_lane_iff hz).mpr ⟨he,hl⟩
  have hm : j ∈ Drift.classPhases (wordDrift P r) P r (wordPos r i) :=
    Drift.mem_classPhases.mpr ⟨hj,cc.symm⟩
  have hb := Drift.stableRank_lt_class_length rfl h.2.1 hm
  obtain ⟨u,hu,eu⟩ := Drift.stableRank_surjective_on_class (r:=Drift.stableRank P r i+1)
    (c:=wordPos r i) rfl h.2.1 (by omega)
  obtain ⟨hup,cup⟩ := Drift.mem_classPhases.mp hu
  obtain ⟨he',hl'⟩ := (same_lane_iff hz).mp cup
  rw [Drift.consistentWord_stableRank_color h hi,decide_eq_false_iff_not] at ci
  rw [Drift.consistentWord_stableRank_color h hj,decide_eq_false_iff_not] at cj
  refine ⟨u,hup,he',hl',?_,score_lt h hk hup hi cup.symm (by omega),
    score_lt h hk hj hup (cup.trans cc) (by omega)⟩
  rw [Drift.consistentWord_stableRank_color h hup,eu,decide_eq_true_eq]
  omega

namespace Scene
open Node
variable (A : Scene P r t) {x y : Node}

def meter (hk : 2 ≤ (wordDrift P r).1) : Meter where
  k := (wordDrift P r).1
  P := P
  lanes := hk
  speed := by
    have := A.word.four_mul_driftL1_le A.word.period_pos
    unfold driftL1 at this;omega
  z := A.z
  x n := (wordPos r (A.phase n)).1
  score n := score P r (A.phase n)

theorem from_white (hk : 2 ≤ (wordDrift P r).1) (hx : x ∈ whites) (hn : x ≠ zeta) :
    (A.meter hk).before x (mate x) :=
  ⟨lane_prior (A.white_pre hx hn),score_prior A.word hk (A.lt _) (A.lt _) (A.white_pre hx hn)⟩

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
    inDir r (A.middle x) = if high A.z x then .south else .north :=
  (inDir_nextPhase A.word.1 (A.lt x)).trans (A.source_dir h.1)

theorem gap_out (h : A.link x y) :
    outDir r (A.middle x) = if high A.z y then .east else .west := by
  rw [← inDir_nextPhase A.word.1 (A.middle_lt x), h.2,A.target_dir (A.reaches h)]

theorem color (h : A.link x y) : lit A.z (x,y) = !(r (A.middle x)) := by
  have he := A.gap_out h
  unfold outDir at he
  rw [A.gap_in h] at he
  cases h₁ : high A.z x <;> cases h₂ : high A.z y <;> cases h₃ : r (A.middle x) <;>
    simp [lit,h₁,h₂,h₃,turn,Direction.right,Direction.left] at he ⊢

theorem projection (hk : 2 ≤ (wordDrift P r).1) (h : A.link x y) :
    (A.meter hk).step x y := by
  have hx : stepX (outDir r (A.middle x)) = dx A.z y := by
    rw [A.gap_out h]
    cases hh : high A.z y <;> simp [dx,hh,stepX]
  have h₁ := score_step (A.middle_lt x) r
  have h₂ := lane_step (A.middle_lt x) r
  rw [h.2,hx,A.gap_score] at h₁
  rw [h.2,hx] at h₂
  simp only [Meter.step,meter]
  constructor
  · have hd := Int.dvd_add h₂ (A.gap_lane x)
    rw [show (wordPos r (A.phase y)).1 - (wordPos r (A.phase x)).1 - dx A.z y =
      (wordPos r (A.phase y)).1 - (wordPos r (A.middle x)).1 - dx A.z y +
        ((wordPos r (A.middle x)).1 - (wordPos r (A.phase x)).1) by omega]
    exact hd
  · omega

theorem echo (hk : 2 ≤ (wordDrift P r).1) (h : A.link x y) (hc : lit A.z (x,y) = false) :
    ∃ z w, A.link z w ∧ lit A.z (z,w) = true ∧ (A.meter hk).before z x := by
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

end Scene
end LangtonsAnt.OddTransit.Spark
